/* SPDX-License-Identifier: MIT */
/* ENGMODEL-OWNER-UNIT: FU-TC-WING */
#include "sharc21489_io.h"

/* Independent literal expectations from HWR B-4..B-11, B-14..B-15,
 * A-124..A-150; no peripheral accesses in this arithmetic/RMW test. */
static const unsigned controls[8] = {
    0xc00, 0xc01, 0x400, 0x401, 0x800, 0x801, 0x4800, 0x4801
};
static const unsigned tdm[8] = {
    0xc04, 0xc17, 0x404, 0x417, 0x804, 0x817, 0x4804, 0x4817
};
static const unsigned chains[16] = {
    0xc43, 0xc47, 0xc4b, 0xc4f, 0x443, 0x447, 0x44b, 0x44f,
    0x843, 0x847, 0x84b, 0x84f, 0x4843, 0x4847, 0x484b, 0x484f
};
static const unsigned data_words[16] = {
    0x2440, 0x2440, 0x2440, 0x2440, 0x2440, 0x2441, 0x2441, 0x2441,
    0x2441, 0x2441, 0x2442, 0x2442, 0x2446, 0x2446, 0x2446, 0x2446
};
static const unsigned data_shifts[16] = {0,6,12,18,24,0,6,12,18,24,0,6,0,6,12,18};

/* TRLC-LINKS: REQ-TC-1642 */
int main(void) {
    unsigned p, c, n, pin, width, shift, source;
    for (p = 0; p < 8; ++p) {
        if (SHARC21489_CONTROL_ADDR(p) != controls[p]) return 1;
        if (SHARC21489_TDM_ADDR(p) != tdm[p]) return 2;
        if (SHARC21489_CLOCK_ADDR(p) != (p < 6 ? 0x2430u : 0x2435u)) return 3;
        if (SHARC21489_FRAME_ADDR(p) != (p < 6 ? 0x2450u : 0x2454u)) return 4;
        if (SHARC21489_CLOCK_SHIFT(p) != (p < 6 ? p * 5u : (p - 6u) * 5u)) return 5;
        for (c = 0; c < 2; ++c) {
            n = 2 * p + c;
            if (SHARC21489_CHAIN_ADDR(p, c) != chains[n]) return 6;
            if (SHARC21489_DATA_ADDR(p, c) != data_words[n]) return 7;
            if (SHARC21489_DATA_SHIFT(p, c) != data_shifts[n]) return 8;
        }
    }
    if (SHARC21489_SELECT_ADDR(6, 0) != 0x4805) return 9;
    if (SHARC21489_SELECT_ADDR(7, 3) != 0x480c) return 10;
    if (SHARC21489_COMPAND_ADDR(0, 0) != 0xc0d) return 11;
    if (SHARC21489_COMPAND_ADDR(5, 3) != 0x814) return 12;
    if (SHARC21489_SERIAL_SOURCE(0, 0) != 0x14) return 13;
    if (SHARC21489_SERIAL_SOURCE(5, 1) != 0x1f) return 14;
    if (SHARC21489_SERIAL_SOURCE(6, 0) != 0x2c) return 15;
    if (SHARC21489_SERIAL_SOURCE(7, 1) != 0x2f) return 16;
    for (pin = 1; pin <= 20; ++pin) {
        if (SHARC21489_PIN_ADDR(pin) != 0x2460u + (pin - 1) / 4) return 17;
        if (SHARC21489_PIN_SHIFT(pin) != ((pin - 1) % 4) * 7) return 18;
        if (SHARC21489_DRIVE_ADDR(pin) != 0x2478u + (pin - 1) / 5) return 19;
        if (SHARC21489_DRIVE_SHIFT(pin) != ((pin - 1) % 5) * 6) return 20;
        if (SHARC21489_PIN_SOURCE(pin) != pin - 1) return 21;
    }
    /* Exhaust every valid field position and source code, including reserved
     * upper bits initially set. The local word is not a fake device model. */
    for (width = 5; width <= 7; ++width)
        for (shift = 0; shift + width <= 30; shift += width)
            for (source = 0; source < (1u << width); ++source) {
                volatile unsigned reg = 0xa5a5a5a5u;
                unsigned mask = ((1u << width) - 1u) << shift;
                sharc21489_field(&reg, shift, width, source);
                if ((reg & mask) != source << shift) return 22;
                if ((reg & ~mask) != (0xa5a5a5a5u & ~mask)) return 23;
            }
    if (SHARC21489_WORD_BITS(32) != 0x1f0u) return 24;
    if ((SHARC21489_FRAME_REQUIRED | SHARC21489_DMA_A | SHARC21489_CHAIN_A |
         SHARC21489_DMA_B | SHARC21489_CHAIN_B | SHARC21489_TRANSMIT) != 0x023c2000u) return 25;
    if ((SHARC21489_SLOT_COUNT(16) | SHARC21489_FRAME_DELAY(1) |
         SHARC21489_TDM_A | SHARC21489_TDM_B) != 0x8001e3u) return 26;
    if (SHARC21489_INTERNAL_CHAIN_MASK != 0x7ffffu) return 27;
    return 0;
}
