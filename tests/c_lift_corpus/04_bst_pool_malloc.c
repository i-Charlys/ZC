/*
 * 04_bst_pool_malloc.c
 *
 * Real-world C11 library benchmark:
 *   - Dynamic malloc/free Binary Search Tree (Node *left, Node *right)
 *   - Core operations: bst_insert (with in-place update on duplicate key),
 *     bst_find, bst_sum (inorder traversal), bst_count, bst_verify_order, bst_free
 *
 * Verifies:
 *   - 2,000 distinct pseudo-random insertions (height ~22-27)
 *   - 500 in-place key updates (node count unchanged, values updated)
 *   - 2,000 exact hits + 1,000 exact misses
 *   - Strict inorder sortedness & exact analytic inorder sum
 *   - Clean postorder bst_free with 0 memory leaks across 10 full stress rounds
 */

#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

#define BST_NUM_KEYS   2000u
#define BST_NUM_UPDATE 500u
#define BST_NUM_MISS   1000u
#define BST_STRESS_RND 10u

typedef struct Node {
    int64_t key;
    int64_t val;
    struct Node *left;
    struct Node *right;
} Node;

static Node *bst_insert(Node *root, int64_t key, int64_t val) {
    if (root == NULL) {
        Node *n = (Node *)malloc(sizeof(Node));
        if (n == NULL) {
            return NULL;
        }
        n->key = key;
        n->val = val;
        n->left = NULL;
        n->right = NULL;
        return n;
    }

    Node *cur = root;
    while (1) {
        if (key < cur->key) {
            if (cur->left == NULL) {
                Node *n = (Node *)malloc(sizeof(Node));
                if (n == NULL) {
                    return root;
                }
                n->key = key;
                n->val = val;
                n->left = NULL;
                n->right = NULL;
                cur->left = n;
                return root;
            }
            cur = cur->left;
        } else if (key > cur->key) {
            if (cur->right == NULL) {
                Node *n = (Node *)malloc(sizeof(Node));
                if (n == NULL) {
                    return root;
                }
                n->key = key;
                n->val = val;
                n->left = NULL;
                n->right = NULL;
                cur->right = n;
                return root;
            }
            cur = cur->right;
        } else {
            cur->val = val;
            return root;
        }
    }
}

static int bst_find(const Node *root, int64_t key, int64_t *out_val) {
    const Node *cur = root;
    while (cur != NULL) {
        if (key < cur->key) {
            cur = cur->left;
        } else if (key > cur->key) {
            cur = cur->right;
        } else {
            *out_val = cur->val;
            return 1;
        }
    }
    return 0;
}

static int64_t bst_sum(const Node *root) {
    if (root == NULL) {
        return 0;
    }
    int64_t lsum = bst_sum(root->left);
    int64_t rsum = bst_sum(root->right);
    return lsum + root->val + rsum;
}

static size_t bst_count(const Node *root) {
    if (root == NULL) {
        return 0u;
    }
    return 1u + bst_count(root->left) + bst_count(root->right);
}

static int bst_verify_order(const Node *root, int *has_prev, int64_t *prev_key) {
    if (root == NULL) {
        return 1;
    }
    if (!bst_verify_order(root->left, has_prev, prev_key)) {
        return 0;
    }
    if (*has_prev && root->key <= *prev_key) {
        return 0;
    }
    *has_prev = 1;
    *prev_key = root->key;
    return bst_verify_order(root->right, has_prev, prev_key);
}

static void bst_free(Node *root) {
    if (root == NULL) {
        return;
    }
    bst_free(root->left);
    bst_free(root->right);
    free(root);
}

/* Bijective 11-bit Feistel permutation for well-balanced deterministic BST keys */
static uint32_t feistel11(uint32_t x, uint32_t seed) {
    uint32_t L = (x >> 6) & 0x1Fu;
    uint32_t R = x & 0x3Fu;
    for (uint32_t r = 0u; r < 3u; r++) {
        uint32_t f = ((R * 37u + seed + r * 17u) ^ (R >> 2)) & 0x1Fu;
        L = (L ^ f) & 0x1Fu;
        uint32_t g = ((L * 29u + seed + r * 31u) ^ (L >> 1)) & 0x3Fu;
        R = (R ^ g) & 0x3Fu;
    }
    return (L << 6) | R;
}

static int64_t perm_key(uint32_t idx, uint32_t seed) {
    uint32_t v = feistel11(idx, seed);
    while (v >= BST_NUM_KEYS) {
        v = feistel11(v, seed);
    }
    /* Map [0, 1999] to even keys in [-2000, 1998] so odd keys are guaranteed misses */
    return ((int64_t)v - 1000) * 2;
}

int main(void) {
    int64_t total_checksum = 0;
    int64_t round0_sum_before = 0;
    int64_t round0_sum_after = 0;
    size_t round0_count = 0u;
    size_t total_hits = 0u;
    size_t total_misses = 0u;

    for (uint32_t rnd = 0u; rnd < BST_STRESS_RND; rnd++) {
        uint32_t seed = (rnd + 1u) * 13u;
        Node *root = NULL;

        /* 1. Insert 2,000 distinct keys */
        int64_t expected_sum_initial = 0;
        for (uint32_t i = 0u; i < BST_NUM_KEYS; i++) {
            int64_t k = perm_key(i, seed);
            int64_t v = k * 3 + (int64_t)(rnd + 7u);
            root = bst_insert(root, k, v);
            expected_sum_initial += v;
        }

        size_t cnt_initial = bst_count(root);
        int64_t sum_initial = bst_sum(root);
        if (cnt_initial != (size_t)BST_NUM_KEYS || sum_initial != expected_sum_initial) {
            printf("FAIL initial insert round=%u\n", rnd);
            bst_free(root);
            return 1;
        }

        /* 2. Update 500 existing keys in-place */
        int64_t expected_sum_updated = expected_sum_initial;
        for (uint32_t i = 0u; i < BST_NUM_UPDATE; i++) {
            int64_t k = perm_key(i * 4u, seed);
            int64_t old_v = k * 3 + (int64_t)(rnd + 7u);
            int64_t new_v = k * 5 - (int64_t)(rnd * 11u + 19u);
            root = bst_insert(root, k, new_v);
            expected_sum_updated += (new_v - old_v);
        }

        size_t cnt_after = bst_count(root);
        int64_t sum_after = bst_sum(root);
        if (cnt_after != (size_t)BST_NUM_KEYS || sum_after != expected_sum_updated) {
            printf("FAIL update round=%u\n", rnd);
            bst_free(root);
            return 2;
        }

        /* 3. Verify strict inorder sortedness */
        int has_prev = 0;
        int64_t prev_key = 0;
        if (!bst_verify_order(root, &has_prev, &prev_key)) {
            printf("FAIL order round=%u\n", rnd);
            bst_free(root);
            return 3;
        }

        /* 4. Probe all 2,000 inserted keys (hits) */
        size_t hits = 0u;
        for (uint32_t i = 0u; i < BST_NUM_KEYS; i++) {
            int64_t k = perm_key(i, seed);
            int64_t found_v = 0;
            if (!bst_find(root, k, &found_v)) {
                printf("FAIL hit missing round=%u i=%u\n", rnd, i);
                bst_free(root);
                return 4;
            }
            int64_t exp_v = (i % 4u == 0u)
                ? (k * 5 - (int64_t)(rnd * 11u + 19u))
                : (k * 3 + (int64_t)(rnd + 7u));
            if (found_v != exp_v) {
                printf("FAIL hit value mismatch round=%u i=%u\n", rnd, i);
                bst_free(root);
                return 5;
            }
            hits++;
        }

        /* 5. Probe 1,000 non-existent odd keys (misses) */
        size_t misses = 0u;
        for (uint32_t i = 0u; i < BST_NUM_MISS; i++) {
            int64_t k = ((int64_t)i - 500) * 2 + 1; /* odd => never inserted */
            int64_t dummy = 0;
            if (bst_find(root, k, &dummy)) {
                printf("FAIL unexpected hit round=%u i=%u\n", rnd, i);
                bst_free(root);
                return 6;
            }
            misses++;
        }

        if (rnd == 0u) {
            round0_count = cnt_after;
            round0_sum_before = sum_initial;
            round0_sum_after = sum_after;
        }
        total_hits += hits;
        total_misses += misses;
        total_checksum += sum_after ^ ((int64_t)(rnd + 1u) * 1000003LL);

        /* 6. Clean free (0 leaks) */
        bst_free(root);
    }

    printf("bst_round0_count=%zu\n", round0_count);
    printf("bst_round0_sum_initial=%lld\n", (long long)round0_sum_before);
    printf("bst_round0_sum_updated=%lld\n", (long long)round0_sum_after);
    printf("bst_total_hits=%zu\n", total_hits);
    printf("bst_total_misses=%zu\n", total_misses);
    printf("bst_stress_10x_checksum=%lld\n", (long long)total_checksum);
    return 0;
}
