#include <linux/crc32.h>
#include <linux/f2fs_fs.h>
#include <linux/f2fs_node_cache.h>
#include <linux/fs.h>
#include <linux/lz4.h>
#include <linux/module.h>
#include <linux/mount.h>
#include <linux/pagemap.h>
#include <linux/shrinker.h>
#include <linux/zsmalloc.h>
#include <trace/hooks/blk.h>
#include <trace/hooks/fs.h>
#include <trace/hooks/vmscan.h>

struct cached_node {
	struct list_head list;
	unsigned long handle;
	unsigned long nid;
	u64 generation;
	u32 checksum;
	unsigned int size;
};

struct compression_buffer {
	unsigned long work[DIV_ROUND_UP(LZ4_MEM_COMPRESS, sizeof(unsigned long))];
	char data[PAGE_SIZE];
};

static struct compression_buffer __percpu *buffers;
static struct zs_pool *pool;
static struct super_block *data_sb;
static u64 generation;
static DEFINE_XARRAY(nodes);
static LIST_HEAD(lru);
static LIST_HEAD(retired);
static unsigned int pending_mounts;
static unsigned int count;
static unsigned long bytes;
static unsigned int swapins, invalidations, shrunk;
static unsigned int max_bytes = 40 * SZ_1M;
static unsigned int shrink_wmark = 75;
static unsigned int comp_ratio = 50;
static unsigned int comp_enable = 1;
static unsigned int trace_enable;

static void free_node(struct cached_node *node)
{
	zs_free(pool, node->handle);
	kfree(node);
}

static struct cached_node *take_locked(unsigned long nid)
{
	struct cached_node *node = __xa_erase(&nodes, nid);

	if (node) {
		list_del(&node->list);
		if (node->generation == generation) {
			bytes -= node->size;
			count--;
		}
	}
	return node;
}

static void trace_delete(unsigned long nid)
{
	if (READ_ONCE(trace_enable))
		pr_info_ratelimited("node_cache: delete idx=%u\n", (unsigned int)nid);
}

static void invalidate(struct super_block *sb, unsigned long nid)
{
	struct cached_node *node;
	bool current_mount;

	if (sb != READ_ONCE(data_sb))
		return;
	xa_lock(&nodes);
	node = sb == data_sb ? take_locked(nid) : NULL;
	current_mount = node && node->generation == generation;
	if (current_mount)
		invalidations++;
	xa_unlock(&nodes);
	if (node)
		free_node(node);
	if (current_mount) {
		trace_delete(nid);
		if (READ_ONCE(trace_enable))
			pr_info_ratelimited("node_cache: invalid idx=%lu\n", nid);
	}
}

static bool valid_node(struct page *page)
{
	const struct f2fs_node *node = page_address(page);

	return page->index && le32_to_cpu(node->footer.nid) == page->index &&
	       le32_to_cpu(node->footer.flag) < 0xfffffff8U;
}

static bool restore(struct page *page)
{
	struct super_block *sb = page->mapping->host->i_sb;
	struct cached_node *node;
	void *src;
	int size;
	bool current_mount;

	if (sb != READ_ONCE(data_sb) || !PageLocked(page))
		return false;
	xa_lock(&nodes);
	node = sb == data_sb ? take_locked(page->index) : NULL;
	current_mount = node && node->generation == generation;
	if (current_mount)
		swapins++;
	xa_unlock(&nodes);
	if (!node)
		return false;
	if (!current_mount)
		goto miss;
	trace_delete(page->index);
	src = zs_map_object(pool, node->handle, ZS_MM_RO);
	size = LZ4_decompress_safe(src, page_address(page), node->size, PAGE_SIZE);
	zs_unmap_object(pool, node->handle);
	if (size != PAGE_SIZE) {
		pr_warn_ratelimited("failed to decompress, len %d idx %lu\n", size, page->index);
		if (READ_ONCE(trace_enable))
			pr_info_ratelimited("node_cache: decompress_fail idx=%lu len=%d\n",
					    page->index, size);
		goto miss;
	}
	if (!valid_node(page) || crc32_le(0, page_address(page), PAGE_SIZE) != node->checksum) {
		if (READ_ONCE(trace_enable))
			pr_info_ratelimited("node_cache: decompress_invalid idx=%lu\n", page->index);
		goto miss;
	}
	xa_lock(&nodes);
	current_mount = node->generation == generation;
	xa_unlock(&nodes);
	if (!current_mount)
		goto miss;
	free_node(node);
	if (READ_ONCE(trace_enable))
		pr_info_ratelimited("node_cache: decompress idx=%lu\n", page->index);
	return true;
miss:
	free_node(node);
	return false;
}

static const struct f2fs_node_cache_ops cache_ops = {
	.restore = restore,
	.invalidate = invalidate,
};

static struct cached_node *compress_node(struct page *page)
{
	struct compression_buffer *buf;
	struct cached_node *node;
	unsigned long handle;
	void *dst;
	int size;

	buf = get_cpu_ptr(buffers);
	size = LZ4_compress_default(page_address(page), buf->data, PAGE_SIZE, PAGE_SIZE, buf->work);
	if (size <= 0 || size >= PAGE_SIZE * READ_ONCE(comp_ratio) / 100) {
		put_cpu_ptr(buffers);
		return NULL;
	}
	if (READ_ONCE(trace_enable))
		pr_info_ratelimited("node_cache: compress idx=%lu\n", page->index);
	handle = zs_malloc(pool, size, GFP_NOWAIT | __GFP_NOWARN);
	if (IS_ERR_VALUE(handle)) {
		put_cpu_ptr(buffers);
		if (READ_ONCE(trace_enable))
			pr_info_ratelimited("node_cache: compress_fail idx=%lu ret=%d\n",
					    page->index, -ENOMEM);
		return NULL;
	}
	dst = zs_map_object(pool, handle, ZS_MM_WO);
	memcpy(dst, buf->data, size);
	zs_unmap_object(pool, handle);
	put_cpu_ptr(buffers);
	node = kmalloc(sizeof(*node), GFP_NOWAIT | __GFP_NOWARN);
	if (!node) {
		zs_free(pool, handle);
		if (READ_ONCE(trace_enable))
			pr_info_ratelimited("node_cache: insert_fail idx=%u ret=%d\n",
					    (unsigned int)page->index, -ENOMEM);
		return NULL;
	}
	node->handle = handle;
	node->size = size;
	node->nid = page->index;
	node->checksum = crc32_le(0, page_address(page), PAGE_SIZE);
	return node;
}

static bool data_node(struct address_space *mapping)
{
	return mapping && mapping->host && mapping->host->i_ino == 1 &&
	       mapping->host->i_sb == READ_ONCE(data_sb);
}

static unsigned long shrink_nodes(unsigned long target)
{
	struct cached_node *node, *next;
	unsigned long freed = 0;
	LIST_HEAD(discard);

	if (!xa_trylock(&nodes))
		return 0;
	while (!list_empty(&lru) && (freed < target || bytes >= READ_ONCE(max_bytes))) {
		node = list_first_entry(&lru, struct cached_node, list);
		take_locked(node->nid);
		list_add(&node->list, &discard);
		freed++;
	}
	shrunk += freed;
	xa_unlock(&nodes);
	list_for_each_entry_safe(node, next, &discard, list)
		free_node(node);
	if (freed && READ_ONCE(trace_enable))
		pr_info_ratelimited("node_cache: shrink freed=%d\n", (int)freed);
	return freed;
}

static void remove_mapping_hook(void *unused, struct address_space *mapping,
				struct folio *folio, bool reclaimed)
{
	struct cached_node *node, *stale = NULL;
	struct super_block *sb;
	int ret = -EINVAL;

	if (IS_ERR_OR_NULL(folio) || !data_node(mapping))
		return;
	sb = mapping->host->i_sb;
	if (!reclaimed) {
		invalidate(sb, folio->index);
		return;
	}
	if (!READ_ONCE(comp_enable) || folio_test_large(folio) ||
	    !folio_test_locked(folio) || !folio_test_uptodate(folio) ||
	    folio_test_dirty(folio) || folio_test_writeback(folio) ||
	    !valid_node(&folio->page) || !READ_ONCE(max_bytes))
		return;
	if (READ_ONCE(bytes) > READ_ONCE(max_bytes))
		shrink_nodes(16);
	node = compress_node(&folio->page);
	if (!node)
		return;
	xa_lock(&nodes);
	if (data_sb == sb && READ_ONCE(comp_enable) && READ_ONCE(max_bytes)) {
		if (pending_mounts) {
			struct cached_node *old = xa_load(&nodes, node->nid);

			if (old && old->generation != generation)
				stale = take_locked(node->nid);
		}
		ret = __xa_insert(&nodes, node->nid, node, GFP_NOWAIT);
	}
	if (!ret) {
		node->generation = generation;
		list_add_tail(&node->list, &lru);
		bytes += node->size;
		count++;
	}
	xa_unlock(&nodes);
	if (stale)
		free_node(stale);
	if (ret) {
		free_node(node);
		if (READ_ONCE(trace_enable))
			pr_info_ratelimited("node_cache: insert_fail idx=%u ret=%d\n",
					    (unsigned int)folio->index,
					    ret == -EBUSY ? -EEXIST : ret);
	} else if (READ_ONCE(trace_enable)) {
		pr_info_ratelimited("node_cache: insert idx=%u\n", (unsigned int)folio->index);
	}
}

static void remove_failed(void *unused, struct address_space *mapping,
			  struct folio *folio, bool reclaimed)
{
	if (reclaimed && !IS_ERR_OR_NULL(folio) && folio_test_locked(folio) &&
	    data_node(mapping))
		invalidate(mapping->host->i_sb, folio->index);
}

static void drain_nodes(struct list_head *list)
{
	struct cached_node *node;

	for (;;) {
		xa_lock(&nodes);
		node = list_first_entry_or_null(list, struct cached_node, list);
		if (!node) {
			if (list == &retired)
				pending_mounts = 0;
			xa_unlock(&nodes);
			break;
		}
		take_locked(node->nid);
		xa_unlock(&nodes);
		free_node(node);
		cond_resched();
	}
}

static void trim_workfn(struct work_struct *work)
{
	drain_nodes(&retired);
}
static DECLARE_WORK(trim_work, trim_workfn);

static unsigned long count_nodes(struct shrinker *shrinker, struct shrink_control *sc)
{
	unsigned int threshold = READ_ONCE(max_bytes) * READ_ONCE(shrink_wmark) / 100;
	unsigned long used, entries;

	xa_lock(&nodes);
	used = bytes;
	entries = count;
	xa_unlock(&nodes);
	if (used <= threshold)
		return SHRINK_EMPTY;
	return (used - threshold) * entries / used ?: SHRINK_EMPTY;
}

static unsigned long scan_nodes(struct shrinker *shrinker, struct shrink_control *sc)
{
	return shrink_nodes(sc->nr_to_scan ?: 1);
}

static struct shrinker node_shrinker = {
	.count_objects = count_nodes,
	.scan_objects = scan_nodes,
};

static void attach(void *unused, struct path *path, struct vfsmount *mnt)
{
	char *buf, *name;
	bool attached = false;

	if (!path || !mnt || !mnt->mnt_sb || mnt->mnt_sb->s_magic != F2FS_SUPER_MAGIC)
		return;
	buf = kmalloc(PATH_MAX, GFP_NOWAIT);
	if (!buf)
		return;
	name = d_path(path, buf, PATH_MAX);
	if (!IS_ERR(name) && !strcmp(name, "/data")) {
		xa_lock(&nodes);
		if (!data_sb) {
			WRITE_ONCE(data_sb, mnt->mnt_sb);
			attached = true;
		}
		xa_unlock(&nodes);
	}
	if (attached)
		pr_info("node_cache module init success with f2fs path=%s\n", name);
	kfree(buf);
}

static void detach(void *unused, struct super_block *sb)
{
	xa_lock(&nodes);
	if (sb && data_sb == sb) {
		WRITE_ONCE(data_sb, NULL);
		generation++;
		pending_mounts++;
		list_splice_tail_init(&lru, &retired);
		count = 0;
		bytes = 0;
		swapins = 0;
		invalidations = 0;
		shrunk = 0;
		schedule_work(&trim_work);
	}
	xa_unlock(&nodes);
}

static ssize_t stat_show(struct kobject *kobj, struct kobj_attribute *attr, char *buf)
{
	unsigned int used, restored, invalid, evicted, entries;
	int live;
	bool active;

	xa_lock(&nodes);
	active = !!data_sb;
	live = pending_mounts + active;
	entries = count;
	used = bytes;
	restored = swapins;
	invalid = invalidations;
	evicted = shrunk;
	xa_unlock(&nodes);
	return sysfs_emit(buf, "init                     %d\nlive_instances           %d\n"
			  "comp_enable              %d\ntrace_enable             %d\n"
			  "cur_cnt                  %u\ncur_bytes                %u\n"
			  "swapin_cnt               %u\ninvalid_cnt              %u\n"
			  "shrink_cnt               %u\n", active, live,
			  (int)READ_ONCE(comp_enable), (int)READ_ONCE(trace_enable),
			  entries, used, restored, invalid, evicted);
}
static struct kobj_attribute stat_attr = __ATTR_RO(stat);

struct cache_setting {
	struct kobj_attribute attr;
	unsigned int *value;
	unsigned int limit;
};

static ssize_t setting_show(struct kobject *kobj, struct kobj_attribute *attr, char *buf)
{
	struct cache_setting *setting = container_of(attr, struct cache_setting, attr);

	return sysfs_emit(buf, "%u\n", READ_ONCE(*setting->value));
}

static ssize_t setting_store(struct kobject *kobj, struct kobj_attribute *attr,
			     const char *buf, size_t len)
{
	struct cache_setting *setting = container_of(attr, struct cache_setting, attr);
	unsigned int value;
	bool flag;
	int ret;

	if (setting->limit == 1) {
		ret = kstrtobool(buf, &flag);
		if (ret)
			return ret;
		value = flag;
	} else {
		ret = kstrtouint(buf, 0, &value);
		if (ret)
			return ret;
		if (value > setting->limit)
			return -EINVAL;
	}
	WRITE_ONCE(*setting->value, value);
	return len;
}

#define CACHE_SETTING(name, limit) \
	static struct cache_setting name##_setting = { \
		__ATTR(name, 0644, setting_show, setting_store), &name, limit \
	}
CACHE_SETTING(comp_enable, 1);
CACHE_SETTING(trace_enable, 1);
CACHE_SETTING(max_bytes, UINT_MAX);
CACHE_SETTING(comp_ratio, 100);
CACHE_SETTING(shrink_wmark, 100);

static struct attribute *attributes[] = {
	&stat_attr.attr, &max_bytes_setting.attr.attr, &shrink_wmark_setting.attr.attr,
	&comp_ratio_setting.attr.attr, &comp_enable_setting.attr.attr,
	&trace_enable_setting.attr.attr, NULL,
};
static const struct attribute_group group = {
	.name = "node_cache",
	.attrs = attributes,
};

static void release_cache(void)
{
	tracepoint_synchronize_unregister();
	cancel_work_sync(&trim_work);
	drain_nodes(&retired);
	drain_nodes(&lru);
	xa_destroy(&nodes);
	zs_destroy_pool(pool);
	free_percpu(buffers);
}

static int __init cache_init(void)
{
	int ret;

	BUILD_BUG_ON(sizeof(struct f2fs_node) != PAGE_SIZE);
	buffers = alloc_percpu(struct compression_buffer);
	if (!buffers) {
		ret = -ENOMEM;
		goto fail;
	}
	pool = zs_create_pool("node_cache_pool");
	if (!pool) {
		free_percpu(buffers);
		ret = -ENOMEM;
		goto fail;
	}
	ret = register_shrinker(&node_shrinker, "f2fs-node-cache");
	if (ret)
		goto free;
	ret = f2fs_register_node_cache(&cache_ops);
	if (ret)
		goto shrink;
	ret = register_trace_android_vh_remove_mapping_failed(remove_failed, NULL);
	if (ret)
		goto unregister;
	ret = register_trace_android_vh_remove_mapping(remove_mapping_hook, NULL);
	if (ret)
		goto failed;
	ret = register_trace_android_vh_put_super(detach, NULL);
	if (ret)
		goto remove;
	ret = sysfs_create_group(kernel_kobj, &group);
	if (ret)
		goto put;
	ret = register_trace_android_vh_do_new_mount_fc(attach, NULL);
	if (!ret) {
		pr_info("node_cache module insmod success\n");
		return 0;
	}
	sysfs_remove_group(kernel_kobj, &group);
put:
	unregister_trace_android_vh_put_super(detach, NULL);
remove:
	unregister_trace_android_vh_remove_mapping(remove_mapping_hook, NULL);
failed:
	unregister_trace_android_vh_remove_mapping_failed(remove_failed, NULL);
unregister:
	f2fs_unregister_node_cache(&cache_ops);
shrink:
	unregister_shrinker(&node_shrinker);
free:
	release_cache();
fail:
	pr_err("Unable to init node_cache: %d\n", ret);
	return ret;
}

static void __exit cache_exit(void)
{
	unregister_trace_android_vh_do_new_mount_fc(attach, NULL);
	sysfs_remove_group(kernel_kobj, &group);
	unregister_trace_android_vh_put_super(detach, NULL);
	unregister_trace_android_vh_remove_mapping(remove_mapping_hook, NULL);
	unregister_trace_android_vh_remove_mapping_failed(remove_failed, NULL);
	f2fs_unregister_node_cache(&cache_ops);
	unregister_shrinker(&node_shrinker);
	release_cache();
}

module_init(cache_init);
module_exit(cache_exit);
MODULE_DESCRIPTION("node cache for f2fs");
MODULE_LICENSE("GPL");
