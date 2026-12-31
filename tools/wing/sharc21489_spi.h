/* SPDX-License-Identifier: MIT */
/* ENGMODEL-OWNER-UNIT: FU-TC-WING */
#ifndef OPEN_SHARC21489_SPI_H
#define OPEN_SHARC21489_SPI_H
#include "sharc21489_io.h"

/* Public ADSP-214xx HWR rev 1.1, B-12: word-addressed SPI registers. */
#define SHARC21489_SPI_CONTROL_ADDR 0x1000u
#define SHARC21489_SPI_FLAGS_ADDR 0x1001u
#define SHARC21489_SPI_STATUS_ADDR 0x1002u
#define SHARC21489_SPI_TX_ADDR 0x1003u
#define SHARC21489_SPI_RX_ADDR 0x1004u
#define SHARC21489_SPI_DMA_ADDR 0x1084u
/* HWR A-222..A-224 table A-115; A-232 table A-118; A-233 table A-119. */
#define SHARC21489_SPI_SELECT_INPUT_ENABLE (1u << 4)
#define SHARC21489_SPI_MSB_FIRST (1u << 9)
#define SHARC21489_SPI_ENABLE (1u << 14)
#define SHARC21489_SPI_TX_FULL (1u << 3)
#define SHARC21489_SPI_RX_FULL (1u << 5)
#define SHARC21489_SPI_SELECT_OUTPUT_ENABLE (1u << 0)

/* HWR B-15; A-209 table A-112; A-210 figure A-119.
 * The select-input bracket spans bits 14..10, despite the printed
 * parenthetical 14..11. All adjacent fields and the bit grid confirm this.
 * Input selectors are five bits; physical DPI pins are numbered 1..14.
 */
#define SHARC21489_DPI_INPUT_ADDR 0x1c00u
#define SHARC21489_DPI_STATUS_ADDR 0x1c31u
#define SHARC21489_DPI_INPUT_SOURCE(pin) ((pin) + 1u)
#define SHARC21489_SPI_DATA_IN_SHIFT 0u
#define SHARC21489_SPI_SELECT_IN_SHIFT 10u
#define SHARC21489_SPI_CLOCK_IN_SHIFT 15u
#define SHARC21489_SPI_INPUT_FROM_PIN(shift, pin) \
    SHARC21489_ROUTE(SHARC21489_DPI_INPUT_ADDR, shift, 5u, \
                    SHARC21489_DPI_INPUT_SOURCE(pin))

/* HWR B-15; A-214 table A-113; A-216 figure A-125;
 * A-218 table A-114; A-219..A-220 figures A-128..A-130.
 * Five six-bit fields per register, valid pins 1..14.
 * Drive sources: 0=disabled, 1=enabled, 0xa=SPI data-out enable.
 */
#define SHARC21489_DPI_OUTPUT_ADDR(pin) (0x1c10u + ((pin) - 1u) / 5u)
#define SHARC21489_DPI_DRIVE_ADDR(pin) (0x1c20u + ((pin) - 1u) / 5u)
#define SHARC21489_DPI_SHIFT(pin) (6u * (((pin) - 1u) % 5u))
#define SHARC21489_SPI_DATA_OUT_SOURCE 0x15u
#define SHARC21489_SPI_DATA_DRIVE_SOURCE 0xau
#define SHARC21489_DPI_OUTPUT(pin, source) \
    SHARC21489_ROUTE(SHARC21489_DPI_OUTPUT_ADDR(pin), SHARC21489_DPI_SHIFT(pin), 6u, source)
#define SHARC21489_DPI_DRIVE(pin, source) \
    SHARC21489_ROUTE(SHARC21489_DPI_DRIVE_ADDR(pin), SHARC21489_DPI_SHIFT(pin), 6u, source)
#endif
