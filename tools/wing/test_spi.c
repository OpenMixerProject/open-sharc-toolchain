/* SPDX-License-Identifier: MIT */
/* ENGMODEL-OWNER-UNIT: FU-TC-WING */
#include "sharc21489_spi.h"
/* Literal checks from HWR B-12/B-15 and A-209..A-233. No device emulation. */
/* TRLC-LINKS: REQ-TC-1642 */
int main(void) {
    if (SHARC21489_SPI_CONTROL_ADDR != 0x1000u) return 1;
    if (SHARC21489_SPI_FLAGS_ADDR != 0x1001u) return 2;
    if (SHARC21489_SPI_STATUS_ADDR != 0x1002u) return 3;
    if (SHARC21489_SPI_TX_ADDR != 0x1003u) return 4;
    if (SHARC21489_SPI_RX_ADDR != 0x1004u) return 5;
    if (SHARC21489_SPI_DMA_ADDR != 0x1084u) return 6;
    if (SHARC21489_DPI_INPUT_ADDR != 0x1c00u) return 7;
    if (SHARC21489_DPI_STATUS_ADDR != 0x1c31u) return 8;
    if (SHARC21489_DPI_OUTPUT_ADDR(2) != 0x1c10u || SHARC21489_DPI_SHIFT(2) != 6) return 9;
    if (SHARC21489_DPI_DRIVE_ADDR(14) != 0x1c22u || SHARC21489_DPI_SHIFT(14) != 18) return 10;
    if (SHARC21489_DPI_INPUT_SOURCE(1) != 2 || SHARC21489_DPI_INPUT_SOURCE(4) != 5) return 11;
    if ((SHARC21489_SPI_SELECT_INPUT_ENABLE | SHARC21489_SPI_MSB_FIRST |
         SHARC21489_SPI_ENABLE) != 0x4210u) return 12;
    if (SHARC21489_SPI_RX_FULL != 32 || SHARC21489_SPI_TX_FULL != 8 ||
        SHARC21489_SPI_SELECT_OUTPUT_ENABLE != 1) return 13;
    if (SHARC21489_SPI_DATA_OUT_SOURCE != 21 || SHARC21489_SPI_DATA_DRIVE_SOURCE != 10) return 14;
    {
        volatile unsigned reg = 0xc0000000u;
        sharc21489_field(&reg, SHARC21489_SPI_DATA_IN_SHIFT, 5, 2);
        sharc21489_field(&reg, SHARC21489_SPI_CLOCK_IN_SHIFT, 5, 4);
        sharc21489_field(&reg, SHARC21489_SPI_SELECT_IN_SHIFT, 5, 5);
        if (reg != 0xc0021402u) return 15;
    }
    return 0;
}
