// SPDX-License-Identifier: GPL-3.0-or-later
#include "audio.h"
#include "fxBase.h"
#ifdef FULL_RACK
#include <stdlib.h>
volatile int selections[] = {FX_TRANSIENTSHAPER, FX_OVERDRIVE, FX_NONE};
#else
static const int selections[] = {FX_NONE, FX_OVERDRIVE};
#endif
#ifdef WING_DSP
#include "runtime.h"
int wingAudioFxType(int pair);
static WingRxBlock rx;
static WingTxBlock tx;
#else
#include "audio_io.h"
int pm audioRxBuf[TDM_INPUTS * BUFFER_COUNT * BUFFER_SIZE];
int pm audioTxBuf[TDM_INPUTS * BUFFER_COUNT * BUFFER_SIZE];
int pm audioLinuxRxBuf[BUFFER_COUNT * BUFFER_SIZE_I2S];
int audioBufferOffset;
sDsp dsp;
extern "C" void audioIoBeginBlock() {}
#endif

int main() {
    for (int n = 0; n < 16; ++n) {
#ifdef WING_DSP
        rx[0][16*n] = 9600 * (n+1);
        rx[0][16*n+1] = -19200 * (n+3);
#else
        ((float*)audioRxBuf)[8*n] = 9600.f * (n+1);
        ((float*)audioRxBuf)[8*n+1] = -19200.f * (n+3);
#endif
    }
#ifndef WING_DSP
    dsp.samplerate = 48000.f;
#endif
#ifdef FULL_RACK
    // The transient shaper passes through its first block while priming the delay.
#ifdef WING_DSP
    if (!wingAudioFx(0, selections[0], 2) || wingAudioFxType(0) != FX_TRANSIENTSHAPER) return 1;
    wingAudioProcess(rx, tx);
#else
    audioFxChangeSlot(0, selections[0], 2);
    if (audioFxSlotStatus(0) != FX_TRANSIENTSHAPER) return 1;
    audioProcessData();
#endif
    for (int n = 0; n < 16; ++n) {
#ifdef WING_DSP
        float l = tx[0][16*n], r = tx[0][16*n+1];
#else
        float l = ((float*)audioTxBuf)[8*n], r = ((float*)audioTxBuf)[8*n+1];
#endif
        if (l != 9600.f*(n+1) || r != -19200.f*(n+3)) return 4;
    }
    // A second object must fit while the old slot is still live. Check the
    // replacement through the real callback, not just the reported type.
    if (malloc(4094)) return 5;
#endif
    float drive[] = {2.f, 0.f, 0.f, 1.f, 1.f, 1.f};
#ifdef WING_DSP
    if (!wingAudioFx(0, selections[1], 2) || wingAudioFxType(0) != FX_OVERDRIVE) return 6;
    if (!wingAudioFxData(0, drive, 6)) return 7;
    wingAudioProcess(rx, tx);
    const float scale = 268435456.f;
#else
    audioFxChangeSlot(0, selections[1], 2);
    if (audioFxSlotStatus(0) != FX_OVERDRIVE) return 6;
    audioFxData(0, drive, 6);
    // Replay the same DMA buffer rather than the next (empty) one.
    audioBufferOffset = 0;
    audioProcessData();
    const float scale = 2147483648.f;
#endif
    for (int c = 0; c < 2; ++c) {
        float prev = 0, y = 0;
        for (int n = 0; n < 16; ++n) {
            float x = 2.f * (c ? -19200.f*(n+3) : 9600.f*(n+1)) / scale;
            float soft = x / (1.f + fabsf(x));
            y = .999f * (y + soft - prev);
            prev = soft;
#ifdef WING_DSP
            float actual = tx[0][16*n+c];
#else
            float actual = ((float*)audioTxBuf)[8*n+c];
#endif
            if (!(fabsf(actual - y*scale) < 8.f)) return 8;
        }
    }
#ifdef FULL_RACK
#ifdef WING_DSP
    if (!wingAudioFx(0, selections[2], 2) || wingAudioFxType(0) != FX_NONE) return 9;
#else
    audioFxChangeSlot(0, selections[2], 2);
    if (audioFxSlotStatus(0) != FX_NONE) return 9;
#endif
    // Both virtual deletes must release their blocks and the heap must coalesce.
    void *all = malloc(4094);
    if (!all) return 10;
    free(all);
#endif
    return 73;
}
