// SPDX-License-Identifier: GPL-3.0-or-later
unsigned ticks(void) {
    unsigned n;
    // Read the low word of the emulation clock counter (PGR A-31).
    __asm__ volatile ("%0 = EMUCLK;" : "=r"(n));
    return n;
}
