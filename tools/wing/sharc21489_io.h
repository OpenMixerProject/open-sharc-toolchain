/* SPDX-License-Identifier: MIT */
/* ENGMODEL-OWNER-UNIT: FU-TC-WING */
#ifndef OPEN_SHARC21489_IO_H
#define OPEN_SHARC21489_IO_H

/* Clean-room subset of ADSP-214xx Hardware Reference rev 1.1 (April 2013).
 * Only numeric facts from that public manual; no vendor SDK dependency.
 * Preconditions: port 0..7, channel 0=A/1=B, physical pin 1..20,
 * selection word 0..3. Arguments to address macros must have no side effects.
 * Addresses are SHARC word addresses, not host byte addresses.
 */

/* HWR B-4..B-11: serial register pairs have non-monotonic base addresses. */
#define SHARC21489_PAIR_BASE(port) \
    ((port) < 2 ? 0xc00u : (port) < 4 ? 0x400u : (port) < 6 ? 0x800u : 0x4800u)
#define SHARC21489_CONTROL_ADDR(port) (SHARC21489_PAIR_BASE(port) + ((port) & 1u))
#define SHARC21489_TDM_ADDR(port) \
    (SHARC21489_PAIR_BASE(port) + (((port) & 1u) ? 0x17u : 4u))
#define SHARC21489_SELECT_ADDR(port, word) \
    (SHARC21489_PAIR_BASE(port) + 5u + 4u * ((port) & 1u) + (word))
#define SHARC21489_COMPAND_ADDR(port, word) \
    (SHARC21489_PAIR_BASE(port) + 0xdu + 4u * ((port) & 1u) + (word))
#define SHARC21489_CHAIN_ADDR(port, channel) \
    (SHARC21489_PAIR_BASE(port) + 0x43u + 8u * ((port) & 1u) + 4u * (channel))
#define SHARC21489_REG(address) ((volatile unsigned *)(address))

/* HWR A-159..A-165, table A-84: standard/multichannel control. */
#define SHARC21489_WORD_BITS(bits) (((bits) - 1u) << 4)
#define SHARC21489_FRAME_REQUIRED (1u << 13)
#define SHARC21489_DMA_A (1u << 18)
#define SHARC21489_CHAIN_A (1u << 19)
#define SHARC21489_DMA_B (1u << 20)
#define SHARC21489_CHAIN_B (1u << 21)
#define SHARC21489_TRANSMIT (1u << 25)

/* HWR A-169..A-170, table A-86. Slot count 1..128, delay 0..15. */
#define SHARC21489_TDM_A 1u
#define SHARC21489_FRAME_DELAY(clocks) ((clocks) << 1)
#define SHARC21489_SLOT_COUNT(slots) (((slots) - 1u) << 5)
#define SHARC21489_TDM_B (1u << 23)
/* Internal chaining only; PCI and external address bits are not included.
 * HWR 3-13, table 3-12. */
#define SHARC21489_INTERNAL_CHAIN_MASK 0x7ffffu

/* DAI routing word addresses: HWR B-14..B-15.
 * Field layouts: A-126/A-128 figs A-61/A-66 (clocks),
 * A-131..A-134 figs A-67..A-73 (data),
 * A-136/A-138 figs A-74/A-78 (frame sync).
 */
#define SHARC21489_CLOCK_ADDR(port) ((port) < 6 ? 0x2430u : 0x2435u)
#define SHARC21489_FRAME_ADDR(port) ((port) < 6 ? 0x2450u : 0x2454u)
#define SHARC21489_CLOCK_SHIFT(port) (5u * ((port) < 6 ? (port) : (port) - 6u))
#define SHARC21489_DATA_NUMBER(port, channel) (2u * (port) + (channel))
#define SHARC21489_DATA_ADDR(port, channel) \
    ((port) < 6 ? 0x2440u + SHARC21489_DATA_NUMBER(port, channel) / 5u : 0x2446u)
#define SHARC21489_DATA_SHIFT(port, channel) \
    (6u * ((port) < 6 ? SHARC21489_DATA_NUMBER(port, channel) % 5u : \
           2u * ((port) - 6u) + (channel)))

/* HWR A-142..A-143, figs A-79..A-83: four 7-bit pin selectors/word.
 * HWR A-149..A-150, figs A-86..A-89: five 6-bit drive selectors/word.
 * The brackets in fig A-86 put the third selector at bits 17..12;
 * its parenthetical text incorrectly repeats 23..18 (the fourth field).
 */
#define SHARC21489_PIN_ADDR(pin) (0x2460u + ((pin) - 1u) / 4u)
#define SHARC21489_PIN_SHIFT(pin) (7u * (((pin) - 1u) % 4u))
#define SHARC21489_DRIVE_ADDR(pin) (0x2478u + ((pin) - 1u) / 5u)
#define SHARC21489_DRIVE_SHIFT(pin) (6u * (((pin) - 1u) % 5u))

/* HWR tables A-76/A-77/A-78, A-124..A-136: a physical pin has the
 * same source code in the clock, receive-data and frame-sync groups.
 * HWR table A-79, A-139..A-140: transmit-data source codes in pin group.
 * HWR table A-81, A-147: constant drive disable/enable codes are 0/1.
 */
#define SHARC21489_PIN_SOURCE(pin) ((pin) - 1u)
#define SHARC21489_SERIAL_SOURCE(port, channel) \
    ((port) < 6 ? 0x14u + 2u * (port) + (channel) : \
                   0x2cu + 2u * ((port) - 6u) + (channel))

/* HWR 10-17..10-19: each destination has its own mux field.
 * Serialized RMW preserves unrelated destinations and reserved bits.
 * Not atomic against another writer; callers must serialize routing changes.
 */
/* TRLC-LINKS: REQ-TC-1642 */
static inline void sharc21489_field(volatile unsigned *reg, unsigned shift,
                                   unsigned width, unsigned source) {
    unsigned mask = ((1u << width) - 1u) << shift;
    *reg = (*reg & ~mask) | ((source << shift) & mask);
}

#define SHARC21489_ROUTE(address, shift, width, source) \
    sharc21489_field(SHARC21489_REG(address), shift, width, source)
#define SHARC21489_CLOCK_FROM_PIN(port, pin) \
    SHARC21489_ROUTE(SHARC21489_CLOCK_ADDR(port), SHARC21489_CLOCK_SHIFT(port), \
                    5u, SHARC21489_PIN_SOURCE(pin))
#define SHARC21489_FRAME_FROM_PIN(port, pin) \
    SHARC21489_ROUTE(SHARC21489_FRAME_ADDR(port), SHARC21489_CLOCK_SHIFT(port), \
                    5u, SHARC21489_PIN_SOURCE(pin))
#define SHARC21489_DATA_FROM_PIN(port, channel, pin) \
    SHARC21489_ROUTE(SHARC21489_DATA_ADDR(port, channel), \
                    SHARC21489_DATA_SHIFT(port, channel), 6u, SHARC21489_PIN_SOURCE(pin))
#define SHARC21489_PIN_FROM_SERIAL(pin, port, channel) \
    SHARC21489_ROUTE(SHARC21489_PIN_ADDR(pin), SHARC21489_PIN_SHIFT(pin), \
                    7u, SHARC21489_SERIAL_SOURCE(port, channel))
#define SHARC21489_PIN_DRIVE(pin, enable) \
    SHARC21489_ROUTE(SHARC21489_DRIVE_ADDR(pin), SHARC21489_DRIVE_SHIFT(pin), 6u, enable)

#endif
