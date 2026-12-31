/* SPDX-License-Identifier: MIT */
/* ENGMODEL-OWNER-UNIT: FU-TC-WING */
#ifndef WING_IRQ_PROBE_H
#define WING_IRQ_PROBE_H

#include <sharc.h>

/* Diagnostic images only. Observe the first receive lane; the firmware's
 * all-lane polling and deadline checks still decide when to process audio. */
volatile unsigned wingRxInterrupts;

/* TRLC-LINKS: REQ-TC-1642 */
static void wingRxComplete(void) {
    ++wingRxInterrupts;
}

/* All four profiles receive on SPORT0A. Set PCI in that lane's chain
 * pointers before enabling DMA (214xx HWR table 3-12, 3-46). At reset
 * SPORT0 maps to P6I (HWR table A-6), vector 17, LIRPTL mask bit 10
 * (PGR table B-2, A-37). */
#define wingProbeInit(ring) do { \
    for (int b = 0; b < RING; ++b) (ring)[b][0].next |= 1u << 19; \
    sharc_install_isr(17, wingRxComplete); \
    __builtin_sysreg_bit_set(SYSREG_LIRPTL, 1u << 10); \
} while (0)

#endif
