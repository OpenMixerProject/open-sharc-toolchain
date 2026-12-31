// SPDX-License-Identifier: GPL-3.0-or-later
#include "audio.h"
#include "runtime.h"
#include "fxOverdrive.h"
#include <new>

fx *fxCreate(int type, int pair, float **in, float **out, int channels) {
    if (type != FX_OVERDRIVE) return 0;
    return new (std::nothrow) fxOverdrive(pair, in, out, channels);
}

extern "C" {
unsigned ticks();
volatile int callback_result[35];
void callback_done() { callback_result[34] = 1; }
}
static volatile int choice = FX_OVERDRIVE;
static WingRxBlock rx;
static WingTxBlock tx;

int main() {
    for (int i = 0; i < 16; ++i) {
        rx[0][i*16] = (i - 7) * 1048576;
        rx[0][i*16+1] = (i + 2) * -524288;
    }
    wingAudioProcess(rx, tx);
    unsigned start = ticks();
    wingAudioProcess(rx, tx);
    callback_result[0] = ticks() - start;
    float params[] = {2.f, 0.f, 0.f, 1.f, 1.f, 1.f};
    if (!wingAudioFx(0, choice, 2) || !wingAudioFxData(0, params, 6)) return 1;
    wingAudioProcess(rx, tx);
    start = ticks();
    wingAudioProcess(rx, tx);
    callback_result[1] = ticks() - start;
    for (int i = 0; i < 16; ++i) {
        callback_result[2+i] = tx[0][i*16];
        callback_result[18+i] = tx[0][i*16+1];
    }
    if (!wingAudioFx(0, FX_NONE, 2)) return 2;
    callback_done();
    return 73;
}
