// SPDX-License-Identifier: GPL-3.0-or-later
#include "fxLibrary.h"
#include <new>

extern "C" {
volatile int phase_result[36];
unsigned ticks();
void phase_done() { phase_result[35] = 1; }
}

static float src[2][16], dst[2][16];
static fx *volatile slot;

int main() {
    float *in[] = {src[0], src[1]}, *out[] = {dst[0], dst[1]};
    for (int i = 0; i < 16; ++i) {
        src[0][i] = 16777216.f * (i - 6);
        src[1][i] = -4194304.f * (i + 1);
    }
    slot = new (std::nothrow) fxPhase90(0, in, out, 2);
    if (!slot) return 1;
    Phase90Settings s = {};
    s.turn = .5f;
    s.invRise = s.invFall = 2.f;
    s.gateLow = .1f;
    s.gateSpan = .8f;
    s.gateK = .05f;
    s.gConst = .2f;
    s.gGate = .125f;
    s.bendScale = .03f;
    s.step = 10000000;
    s.stage2Gain = 2.f;
    s.inHp = .01f;
    s.outHp = .02f;
    s.mixer.lim = 1.f;
    s.mixer.k1 = .5f;
    float packet[1 + sizeof(s) / sizeof(float)] = {48000.f};
    memcpy(packet + 1, &s, sizeof(s));
    float frame[50];
    int n = x32FxPart(frame, packet, sizeof(packet) / sizeof(float), 9, 0);
    slot->rxData(frame, n);
    slot->process();
    unsigned start = ticks();
    slot->process();
    phase_result[0] = ticks() - start;
    phase_result[1] = slot->lastTransferId();
    phase_result[2] = sizeof(fxPhase90);
    for (int c = 0; c < 2; ++c)
        for (int i = 0; i < 16; ++i) phase_result[3 + c*16 + i] = (int)dst[c][i];
    delete slot;
    phase_done();
    return phase_result[1] == 9 ? 73 : 2;
}
