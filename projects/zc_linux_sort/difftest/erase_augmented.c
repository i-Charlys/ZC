// SPDX-License-Identifier: GPL-2.0
/* `rb_erase_augmented` is inline: this copy reaches the original's fix-up. */
#define __rb_erase_color zcorig___rb_erase_color
#include <linux/rbtree_augmented.h>

void zcorig_erase_augmented(struct rb_node *node, struct rb_root *root,
			    const struct rb_augment_callbacks *augment);

void zcorig_erase_augmented(struct rb_node *node, struct rb_root *root,
			    const struct rb_augment_callbacks *augment)
{
	rb_erase_augmented(node, root, augment);
}
