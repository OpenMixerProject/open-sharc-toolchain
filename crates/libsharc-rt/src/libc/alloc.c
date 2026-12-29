// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* Bounded, single-context heap. Sizes and addresses are SHARC 32-bit words
 * (CHAR_BIT == 32, size_t == unsigned int), NOT octets. This member is lazy:
 * its 4096-word DM arena is linked only when an allocation function is used.
 * __f40 gives the arena the ABI's maximum alignment (two words), independently
 * of the selected double format. Headers and payloads are even-sized as well.
 *
 * First-fit blocks: [total words, previous size | busy, payload...]. Sizes
 * are even, so the busy bit shares the previous size's low bit.
 * Every block is at least four words. Free blocks are eagerly coalesced;
 * allocation scans forward, free checks only its neighbors. No locks or IRQ safety.
 * Zero-sized requests return null; realloc(p, 0) frees p. Invalid pointers and
 * double frees have undefined behavior, as in C. Maximum payload: 4094 words.
 */
#include <string.h>

#define HEAP_WORDS 4096u
#define HEADER_WORDS 2u
#define MIN_BLOCK 4u

static union {
    __f40 alignment;
    unsigned words[HEAP_WORDS];
} heap;
static unsigned initialized;

/* Reject before rounding, so even UINT_MAX cannot wrap into a small block. */
static unsigned block_words(unsigned n)
{
    if (n == 0 || n > HEAP_WORDS - HEADER_WORDS)
        return 0;
    return ((n + 1u) & ~1u) + HEADER_WORDS;
}

/* Claim a free block, splitting only when a usable block remains. */
static void claim(unsigned at, unsigned need)
{
    unsigned rest = heap.words[at] - need;
    if (rest >= MIN_BLOCK) {
        heap.words[at] = need;
        heap.words[at + need] = rest;
        heap.words[at + need + 1u] = need;
        if (at + need + rest < HEAP_WORDS)
            heap.words[at + need + rest + 1u] = rest | (heap.words[at + need + rest + 1u] & 1u);
    }
    heap.words[at + 1u] |= 1u;
}

void *malloc(unsigned n)
{
    unsigned need = block_words(n), at;
    if (!need)
        return 0;
    if (!initialized) {
        heap.words[0] = HEAP_WORDS;
        heap.words[1] = 0;
        initialized = 1;
    }
    for (at = 0; at < HEAP_WORDS; at += heap.words[at]) {
        if (!(heap.words[at + 1u] & 1u) && heap.words[at] >= need) {
            claim(at, need);
            return heap.words + at + HEADER_WORDS;
        }
    }
    return 0;
}

void free(void *p)
{
    unsigned at, prev, next;
    if (!p)
        return;
    at = (unsigned *)p - heap.words - HEADER_WORDS;
    heap.words[at + 1u] &= ~1u;
    prev = at - heap.words[at + 1u];
    next = at + heap.words[at];
    if (at && !(heap.words[prev + 1u] & 1u))
        at = prev;
    if (next < HEAP_WORDS && !(heap.words[next + 1u] & 1u))
        next += heap.words[next];
    heap.words[at] = next - at;
    if (next < HEAP_WORDS)
        heap.words[next + 1u] = (next - at) | 1u;
}

void *calloc(unsigned count, unsigned size)
{
    unsigned n;
    unsigned *p;
    /* Two factors bounded by the arena cannot overflow a word. */
    if (size > HEAP_WORDS || count > HEAP_WORDS)
        return 0;
    n = count * size;
    p = malloc(n);
    if (p)
        memset(p, 0, n);
    return p;
}

void *realloc(void *p, unsigned n)
{
    unsigned at, need, old, next;
    unsigned *q;
    if (!p)
        return malloc(n);
    if (!n) {
        free(p);
        return 0;
    }
    need = block_words(n);
    if (!need)
        return 0;
    at = (unsigned *)p - heap.words - HEADER_WORDS;
    old = heap.words[at];
    if (need <= old) {
        /* Split a shrink and coalesce its tail with an existing free neighbor. */
        claim(at, need);
        if (heap.words[at] != old)
            free(heap.words + at + need + HEADER_WORDS);
        return p;
    }
    next = at + old;
    if (next < HEAP_WORDS && !(heap.words[next + 1u] & 1u) &&
        old + heap.words[next] >= need) {
        heap.words[at] += heap.words[next];
        if (at + heap.words[at] < HEAP_WORDS)
            heap.words[at + heap.words[at] + 1u] = heap.words[at] | 1u;
        claim(at, need);
        return p;
    }
    q = malloc(n);
    if (!q)
        return 0; /* The original allocation remains live and unchanged. */
    memcpy(q, p, old - HEADER_WORDS);
    free(p);
    return q;
}
