// SPDX-License-Identifier: GPL-3.0-or-later
// ADSP-21371 simulator only. Enable MS0/MS1 before crt0 clears external BSS.
// SDRRC, SDCTL and EPCTL addresses: ADSP-2137x HWR A-188.
    .section .text;
    .global _start;
    .type _start, @function;
_start:
    R0 = 0x307f7;
    DM(0x1802) = R0;
    R0 = 0x6305537b;
    DM(0x1800) = R0;
    R0 = 0xf3;
    DM(0x1801) = R0;
    JUMP __sharc_start;
    .size _start, . - _start;
