// SPDX-License-Identifier: GPL-3.0-or-later
int check_layout(volatile int *global, volatile int *local, unsigned bits, unsigned d, unsigned p) {
    if (bits != __CHAR_BIT__ || d != __SIZEOF_DOUBLE__ || p != __SIZEOF_POINTER__) return 0;
    if (((unsigned)global | (unsigned)local) & 15u) return 0;
    volatile int *base = (volatile int *)0xb9000;
    base[1] = 73;
    base[4] = 24;
    return 1;
}
