// SPDX-License-Identifier: GPL-3.0-or-later
// One slot so a second allocation must fail, even if the first fits twice.
#ifndef ARENA_WORDS
#define ARENA_WORDS 128
#endif
static unsigned words[ARENA_WORDS];
static int live, releases;
void *malloc(unsigned n) {
    if (live || !n || n > ARENA_WORDS) return 0;
    live = 1;
    return words;
}
void free(void *p) {
    if (p == words && live) {
        live = 0;
        ++releases;
    }
}
int released(void) { return !live && releases == 1; }
