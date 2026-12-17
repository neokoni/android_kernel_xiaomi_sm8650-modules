#include <linux/ctype.h>
#include <linux/input/pm8941-pwrkey.h>
#include <linux/ioport.h>
#include <linux/kmsg_dump.h>
#include <linux/kstrtox.h>
#include <linux/mm.h>
#include <linux/module.h>
#include <linux/mtd/mtd.h>
#include <linux/of.h>
#include <linux/platform_device.h>
#include <linux/pstore_ram.h>
#include <linux/reboot.h>
#include <linux/sizes.h>
#include <linux/slab.h>
#include <linux/string.h>
#include <linux/timekeeping.h>
#include <linux/vmalloc.h>
#include <linux/workqueue.h>

#define OOPS_DEVICE "block2mtd: /dev/block/by-name/oops"
#define OOPS_MAGIC_V1 0x5d005d00
#define OOPS_MAGIC 0x5d005e00

struct oops_record {
	u32 sequence;
	u32 magic;
	ktime_t timestamp;
};

#define LOG_OFFSET offsetof(struct oops_record, timestamp)

static unsigned long record_size = SZ_4K;
static char mtddev[80];
static char fingerprint[64];
static int boot_mode, boot_index, dump_oops = 1;
module_param(record_size, ulong, 0400);
MODULE_PARM_DESC(record_size, "record size for MTD OOPS pages in bytes (default 4096)");
module_param_string(mtddev, mtddev, sizeof(mtddev), 0400);
MODULE_PARM_DESC(mtddev, "name or index number of the MTD device to use");
module_param_string(fingerprint, fingerprint, sizeof(fingerprint), 0644);
module_param(boot_mode, int, 0600);
MODULE_PARM_DESC(boot_mode, "boot_mode (default 0)");
module_param(boot_index, int, 0600);
MODULE_PARM_DESC(boot_index, "boot_index (default 0)");
module_param(dump_oops, int, 0600);
MODULE_PARM_DESC(dump_oops, "set to 1 to dump oopses, 0 to only dump panics (default 1)");

static DEFINE_MUTEX(dump_lock);
static struct oops_record *record;
static struct mtd_info *target;
static u64 target_generation;
static int target_index = -1;
static int active_slot = -1;
static u32 next_sequence;
static bool has_dumped;
static u8 *io_buffer;
static size_t io_size;

static struct {
	struct platform_device *device;
	phys_addr_t start;
	size_t size;
} pmsg_source;

static void report_time(struct tm *now)
{
	struct timespec64 time;

	ktime_get_coarse_real_ts64(&time);
	time64_to_tm(time.tv_sec, 8 * 3600, now);
}

static size_t add_reason(char *dest, const char *reason)
{
	static const char title[] = "\n ---mtdoops report start--- \n";
	const char *mode;
	char header[220];
	struct tm now;
	size_t len;

	report_time(&now);
	kernel_param_lock(THIS_MODULE);
	mode = boot_mode == 0 ? "normal" : boot_mode == 1 ? "recovery" :
	       boot_mode == 2 ? "poweroff_charger" : "";
	len = snprintf(header, sizeof(header),
		       "\n```\n## Boot_Index: %d\n## Oops_Index: %d\n### Build: %s\n"
		       "## REASON: %s\n#### LOG TYPE:LAST KMSG\n## BOOT MODE:%s\n"
		       "##### %04ld-%02d-%02d %02d:%02d:%02d\n```c\n",
		       boot_index, (int)record->sequence, fingerprint, reason, mode,
		       now.tm_year + 1900, now.tm_mon + 1, now.tm_mday,
		       now.tm_hour, now.tm_min, now.tm_sec);
	kernel_param_unlock(THIS_MODULE);
	memcpy(dest, title, sizeof(title) - 1);
	len = min(len, sizeof(header));
	memcpy(dest + sizeof(title) - 1, header, len);
	return sizeof(title) - 1 + len;
}

static void append_pmsg(char *dest, size_t available)
{
	char header[80];
	struct tm now;
	size_t len;
	ssize_t copied;

	if (!available || !pmsg_source.device)
		return;
	copied = ramoops_copy_pmsg_range(pmsg_source.start, pmsg_source.size,
				       dest, available);
	if (copied < 0) {
		pr_warn_ratelimited("mtdoops: PMSG snapshot failed (%zd)\n", copied);
		return;
	}
	report_time(&now);
	len = scnprintf(header, sizeof(header),
			"\n```\n#### LOG TYPE:LAST LOGCAT\n#####%04ld-%02d-%02d %02d:%02d:%02d\n```\n",
			now.tm_year + 1900, now.tm_mon + 1, now.tm_mday,
			now.tm_hour, now.tm_min, now.tm_sec);
	memcpy(dest, header, min(len, available));
}

static bool newer_sequence(u32 candidate, u32 latest)
{
	if (candidate == U32_MAX)
		return false;
	if (latest == U32_MAX || (candidate < BIT(30) && latest > 3 * BIT(30)))
		return true;
	return candidate > latest && (candidate < 3 * BIT(30) ||
		(candidate > 3 * BIT(30) && latest > BIT(31)));
}

static bool is_block2mtd(struct mtd_info *master)
{
	return master->type == MTD_RAM &&
	       !strcmp(module_name(master->owner), "block2mtd");
}

static int prepare_io_buffer(struct mtd_info *mtd)
{
	struct mtd_info *master = mtd_get_master(mtd);
	size_t wanted;

	if (io_buffer)
		return 0;
	if (!is_vmalloc_addr(record) || is_block2mtd(master)) {
		io_buffer = (u8 *)record;
		io_size = record_size;
		return 0;
	}

	wanted = min_t(size_t, record_size, max_t(size_t, SZ_128K, mtd->writesize));
	io_size = rounddown(wanted, mtd->writesize);
	io_buffer = kmalloc(io_size, GFP_KERNEL | __GFP_NORETRY | __GFP_NOWARN);
	if (!io_buffer) {
		io_size = rounddown(min_t(size_t, record_size,
					   max_t(size_t, PAGE_SIZE, mtd->writesize)),
				    mtd->writesize);
		io_buffer = kmalloc(io_size, GFP_KERNEL);
	}
	return io_buffer ? 0 : -ENOMEM;
}

static int read_bytes(struct mtd_info *mtd, u32 offset, size_t len)
{
	size_t read;
	int ret;

	ret = mtd_read(mtd, offset, len, &read, io_buffer);
	if (ret < 0 && !mtd_is_bitflip(ret))
		return ret;
	return read == len ? 0 : -EIO;
}

static int block_available(struct mtd_info *mtd, u32 offset)
{
	int ret;

	ret = mtd_block_isbad(mtd, offset);
	if (!ret)
		ret = mtd_block_isreserved(mtd, offset);
	return ret < 0 ? ret : !ret;
}

static int scan_slots(struct mtd_info *mtd, int slots, int *latest, u32 *sequence)
{
	const struct oops_record *header = (const struct oops_record *)io_buffer;
	size_t header_size = roundup(sizeof(*header), mtd->writesize);
	u32 block = U32_MAX;
	int available = 0;
	int slot, ret;

	for (slot = 0; slot < slots; slot++) {
		u32 offset = slot * record_size;
		u32 start = rounddown(offset, mtd->erasesize);

		if (start != block) {
			block = start;
			available = block_available(mtd, block);
			if (available < 0)
				return available;
		}
		if (!available)
			continue;
		ret = read_bytes(mtd, offset, header_size);
		if (ret)
			return ret;
		if (header->magic != OOPS_MAGIC && header->magic != OOPS_MAGIC_V1)
			continue;
		if (newer_sequence(header->sequence, *sequence)) {
			*latest = slot;
			*sequence = header->sequence;
		}
	}
	return 0;
}

static int slot_is_erased(struct mtd_info *mtd, u32 offset)
{
	size_t done;
	int ret;

	for (done = 0; done < record_size;) {
		size_t len = min_t(size_t, io_size, record_size - done);

		ret = read_bytes(mtd, offset + done, len);
		if (ret)
			return ret;
		if (memchr_inv(io_buffer, 0xff, len))
			return 0;
		done += len;
	}
	return 1;
}

static void write_record(struct mtd_info *mtd, u32 offset)
{
	size_t done;
	int ret;

	for (done = 0; done < record_size;) {
		size_t len = min_t(size_t, io_size, record_size - done);
		size_t written = 0;

		if (io_buffer != (u8 *)record)
			memcpy(io_buffer, (u8 *)record + done, len);
		ret = mtd_write(mtd, offset + done, len, &written, io_buffer);
		if (!ret && written != len)
			ret = -EIO;
		if (ret) {
			pr_err("mtdoops: write failed (%d, %zu of %lu bytes)\n",
			       ret, done + written, record_size);
			return;
		}
		done += len;
	}
}

static int erase_block(struct mtd_info *mtd, u32 offset)
{
	struct erase_info erase = {
		.addr = offset,
		.len = mtd->erasesize,
	};
	int attempt, ret;

	for (attempt = 0; attempt < 3; attempt++) {
		ret = mtd_erase(mtd, &erase);
		if (!ret)
			return 0;
	}
	return ret;
}

static int prepare_slot(struct mtd_info *mtd)
{
	int slots = (u32)mtd->size / record_size;
	int latest = -1;
	u32 sequence = U32_MAX;
	u32 failed_block = U32_MAX;
	int step, ret;

	ret = prepare_io_buffer(mtd);
	if (ret)
		return ret;
	ret = scan_slots(mtd, slots, &latest, &sequence);
	if (ret)
		return ret;

	for (step = 1; step <= slots; step++) {
		int slot = (latest + step) % slots;
		u32 offset = slot * record_size;
		u32 start = rounddown(offset, mtd->erasesize);
		u32 end = start + mtd->erasesize;
		bool protects_latest = latest >= 0 &&
			start < (latest + 1) * record_size &&
			end > latest * record_size;

		if (start == failed_block || offset + record_size > end ||
		    end > mtd->size)
			continue;
		ret = block_available(mtd, start);
		if (ret < 0)
			return ret;
		if (!ret)
			continue;
		ret = slot_is_erased(mtd, offset);
		if (ret < 0)
			return ret;
		if (!ret) {
			if (protects_latest || offset - start >= record_size)
				continue;
			ret = erase_block(mtd, start);
			if (ret == -EIO) {
				failed_block = start;
				pr_warn_ratelimited("mtdoops: skipping failed erase block at %#x\n",
						    start);
				continue;
			}
			if (ret)
				return ret;
		}
		active_slot = slot;
		next_sequence = latest < 0 ? 1 : sequence + 1;
		if (next_sequence == U32_MAX)
			next_sequence = 0;
		return 0;
	}
	return failed_block == U32_MAX ? -ENOSPC : -EIO;
}

static struct mtd_info *lock_oops_device(void)
{
	struct mtd_info *mtd, *selected;
	u64 generation;
	int index;

	mutex_lock(&dump_lock);
	if (!target) {
		mutex_unlock(&dump_lock);
		return ERR_PTR(-ENODEV);
	}
	selected = target;
	index = selected->index;
	generation = target_generation;
	mutex_unlock(&dump_lock);

	mtd = get_mtd_device(selected, index);
	if (IS_ERR(mtd))
		return mtd;

	mutex_lock(&dump_lock);
	if (target != mtd || target_generation != generation) {
		mutex_unlock(&dump_lock);
		put_mtd_device(mtd);
		return ERR_PTR(-ENODEV);
	}
	return mtd;
}

static void unlock_oops_device(struct mtd_info *mtd)
{
	mutex_unlock(&dump_lock);
	put_mtd_device(mtd);
}

static void prepare_oops(struct work_struct *work)
{
	struct mtd_info *mtd;
	int ret;

	mtd = lock_oops_device();
	if (IS_ERR(mtd))
		return;
	if (active_slot < 0) {
		ret = prepare_slot(mtd);
		if (ret)
			pr_warn("mtdoops: could not prepare a slot (%d)\n", ret);
	}
	unlock_oops_device(mtd);
}

static DECLARE_WORK(prepare_work, prepare_oops);

static bool matches_target(const struct mtd_info *mtd)
{
	if (IS_ENABLED(CONFIG_TARGET_PRODUCT_HOUJI) &&
	    target_index == 0 && record_size == SZ_2M)
		return mtd->index == 0 && mtd->name &&
		       !strcmp(mtd->name, OOPS_DEVICE) &&
		       mtd->type == MTD_RAM && mtd->size == SZ_16M &&
		       mtd->erasesize == SZ_2M;

	return target_index == mtd->index ||
	       (mtd->name && !strcmp(mtddev, mtd->name));
}

static bool writable_extent(struct mtd_info *mtd)
{
	struct mtd_info *part = mtd;
	u64 offset = 0;

	for (; part->parent; part = part->parent) {
		u64 limit = min_t(u64, part->parent->size, S64_MAX);

		if (part->part.offset > limit || offset > limit - part->part.offset)
			return false;
		offset += part->part.offset;
		if (mtd->size > limit - offset)
			return false;
	}

	return !mtd_mod_by_eb(offset, mtd);
}

static void attach_oops_device(struct mtd_info *mtd)
{
	struct mtd_info *master = mtd_get_master(mtd);

	if (target || !matches_target(mtd))
		return;
	if (!(mtd->flags & MTD_WRITEABLE) || !master->_erase ||
	    (!master->_read && !master->_read_oob) ||
	    (!master->_write && !master->_write_oob) ||
	    master->numeraseregions > 1 || (mtd->flags & MTD_SLC_ON_MLC_EMULATION) ||
	    mtd->erasesize != master->erasesize ||
	    !mtd->writesize || mtd->writesize != master->writesize ||
	    record_size % mtd->writesize ||
	    record_size > mtd->erasesize || mtd->erasesize % mtd->writesize ||
	    mtd->size < 2ULL * mtd->erasesize || mtd->size > SZ_16M ||
	    (is_block2mtd(master) && !IS_ALIGNED(mtd->erasesize, PAGE_SIZE)) ||
	    !writable_extent(mtd)) {
		pr_warn("mtdoops: mtd%d (%s) cannot safely use %lu-byte records\n",
			mtd->index, mtd->name, record_size);
		return;
	}

	mutex_lock(&dump_lock);
	target_generation++;
	target = mtd;
	schedule_work(&prepare_work);
	mutex_unlock(&dump_lock);
	pr_info("mtdoops: attached to mtd%d (%s)\n", mtd->index, mtd->name);
}

static void detach_oops_device(struct mtd_info *mtd)
{
	if (target != mtd)
		return;

	mutex_lock(&dump_lock);
	target = NULL;
	target_generation++;
	active_slot = -1;
	has_dumped = false;
	if (io_buffer != (u8 *)record)
		kfree(io_buffer);
	io_buffer = NULL;
	mutex_unlock(&dump_lock);
}

static struct mtd_notifier oops_user = {
	.add = attach_oops_device,
	.remove = detach_oops_device,
};

static void save_report(const char *reason)
{
	struct kmsg_dump_iter iter = {};
	struct mtd_info *mtd;
	char *log;
	size_t bytes = 0, reason_len, kmsg_size;
	u32 offset;
	int ret;

	mtd = lock_oops_device();
	if (IS_ERR(mtd)) {
		pr_warn_ratelimited("mtdoops: target unavailable (%ld)\n", PTR_ERR(mtd));
		return;
	}
	if (active_slot < 0) {
		ret = prepare_slot(mtd);
		if (ret) {
			pr_warn("mtdoops: could not prepare a slot (%d)\n", ret);
			goto unlock;
		}
	}

	offset = active_slot * record_size;
	if (has_dumped) {
		ret = block_available(mtd, offset);
		if (ret > 0)
			ret = erase_block(mtd, offset);
		else if (!ret)
			ret = -EIO;
		if (ret) {
			pr_warn("mtdoops: could not erase slot %d before writing (%d)\n",
				active_slot, ret);
			goto unlock;
		}
	}
	memset(record, 0xff, record_size);
	record->sequence = next_sequence;
	log = (char *)record + LOG_OFFSET;
	kmsg_size = min_t(size_t, SZ_512K, record_size / 2) - LOG_OFFSET;
	kmsg_dump_rewind(&iter);
	kmsg_dump_get_buffer(&iter, true, log, kmsg_size, &bytes);
	reason_len = add_reason(log, reason);
	bytes = max(min(bytes, kmsg_size), reason_len);
	append_pmsg(log + bytes, record_size - LOG_OFFSET - bytes);
	record->magic = OOPS_MAGIC;
	record->timestamp = ktime_get_real();
	write_record(mtd, offset);
	if (record_size == mtd->erasesize)
		has_dumped = true;
	else
		active_slot = -1;
unlock:
	unlock_oops_device(mtd);
}

static int on_reboot(struct notifier_block *nb, unsigned long event, void *data)
{
	if (event == SYS_RESTART)
		save_report("Restart");
	else if (event == SYS_POWER_OFF)
		save_report("PowerOff");
	return NOTIFY_OK;
}

static int on_long_press(struct notifier_block *nb, unsigned long event, void *data)
{
	save_report("Long Press");
	return NOTIFY_DONE;
}

static struct notifier_block reboot_hook = {
	.notifier_call = on_reboot,
	.priority = 255,
};

static struct notifier_block power_hook = {
	.notifier_call = on_long_press,
	.priority = 255,
};

static bool pmsg_driver_registered;

static int read_legacy_size(struct device_node *node, const char *name, u32 *size)
{
	int ret;

	ret = of_property_read_u32(node, name, size);
	if (ret == -EINVAL) {
		*size = 0;
		return 0;
	}
	if (ret)
		return ret;
	return *size > INT_MAX ? -EOVERFLOW : 0;
}

static int mtdoops_pmsg_probe(struct platform_device *pdev)
{
	struct resource *res;
	resource_size_t size;
	phys_addr_t start;
	u32 console_size, pmsg_size;
	int ret;

	res = platform_get_resource(pdev, IORESOURCE_MEM, 0);
	if (!res || res->end < res->start)
		return -EINVAL;
	size = resource_size(res);
	if (!size)
		return -EINVAL;

	ret = read_legacy_size(pdev->dev.of_node, "console-size", &console_size);
	if (ret)
		return ret;
	ret = read_legacy_size(pdev->dev.of_node, "pmsg-size", &pmsg_size);
	if (ret)
		return ret;
	if (console_size > size || pmsg_size > size - console_size)
		return -EINVAL;
	if (!pmsg_size)
		return -ENODATA;

	start = res->end - (pmsg_size - 1);
	mutex_lock(&dump_lock);
	if (pmsg_source.device) {
		ret = -EBUSY;
		goto unlock;
	}
	ret = ramoops_copy_pmsg_range(start, pmsg_size, NULL, 0);
	if (ret == -ENOENT && IS_ENABLED(CONFIG_TARGET_PRODUCT_HOUJI) &&
	    res->start == 0xa7000000 && size == SZ_4M &&
	    console_size == SZ_2M && pmsg_size == SZ_2M) {
		pmsg_size = SZ_1M;
		start = res->end - (pmsg_size - 1);
		ret = ramoops_copy_pmsg_range(start, pmsg_size, NULL, 0);
	}
	if (!ret) {
		pmsg_source.device = pdev;
		pmsg_source.start = start;
		pmsg_source.size = pmsg_size;
	}
unlock:
	mutex_unlock(&dump_lock);
	return ret == -ENODEV ? -EPROBE_DEFER : ret;
}

static void mtdoops_pmsg_remove(struct platform_device *pdev)
{
	mutex_lock(&dump_lock);
	if (pmsg_source.device == pdev) {
		pmsg_source.device = NULL;
		pmsg_source.start = 0;
		pmsg_source.size = 0;
	}
	mutex_unlock(&dump_lock);
}

static const struct of_device_id mtdoops_pmsg_of_match[] = {
	{ .compatible = "xiaomi,mtdoops_pmsg" },
	{}
};

static struct platform_driver mtdoops_pmsg_driver = {
	.probe = mtdoops_pmsg_probe,
	.remove_new = mtdoops_pmsg_remove,
	.driver = {
		.name = "mtdoops_pmsg",
		.of_match_table = mtdoops_pmsg_of_match,
	},
};

static int __init houji_mtdoops_init(void)
{
	unsigned int index;
	int ret;

	if (!mtddev[0] || record_size < SZ_4K || record_size > SZ_16M ||
	    record_size % SZ_4K)
		return -EINVAL;
	if (isdigit(mtddev[0]) && !strchr(mtddev, '\n') &&
	    !kstrtouint(mtddev, 0, &index) && index <= INT_MAX)
		target_index = index;

	record = kvmalloc(record_size, GFP_KERNEL);
	if (!record)
		return -ENOMEM;

	ret = register_reboot_notifier(&reboot_hook);
	if (ret)
		goto release;
	ret = pm8941_pwrkey_register_bark_notifier(&power_hook);
	if (ret)
		goto unregister_reboot;

	ret = platform_driver_register(&mtdoops_pmsg_driver);
	if (ret)
		pr_warn("mtdoops: could not register the PMSG platform driver (%d)\n", ret);
	else
		pmsg_driver_registered = true;

	register_mtd_user(&oops_user);
	return 0;

unregister_reboot:
	unregister_reboot_notifier(&reboot_hook);
release:
	kvfree(record);
	return ret;
}

static void __exit houji_mtdoops_exit(void)
{
	pm8941_pwrkey_unregister_bark_notifier(&power_hook);
	unregister_reboot_notifier(&reboot_hook);
	unregister_mtd_user(&oops_user);
	cancel_work_sync(&prepare_work);
	if (pmsg_driver_registered)
		platform_driver_unregister(&mtdoops_pmsg_driver);
	kvfree(record);
}

module_init(houji_mtdoops_init);
module_exit(houji_mtdoops_exit);
MODULE_SOFTDEP("pre: block2mtd");
MODULE_LICENSE("GPL");
