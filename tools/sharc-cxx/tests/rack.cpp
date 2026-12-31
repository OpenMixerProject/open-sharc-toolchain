// SPDX-License-Identifier: GPL-3.0-or-later
#include "fxKernel.h"
#include <new>

struct Gain {
    static const fxType Type = FX_DEMO;
    struct Settings { float gains[48]; };
    struct State { float gain; };
    enum { RingWords = 0 };
    static bool valid(const Settings &s) { return fxFiniteWords(&s, 48); }
    static void update(State &state, const Settings &s) { state.gain = s.gains[47]; }
    static void start(State &state, float *, const Settings &s) { update(state, s); }
    static void process(State &state, const Settings &, const float *in[2], float *out[2]) {
        for (int i = 0; i < 16; ++i) {
            out[0][i] = in[1][i] * state.gain;
            out[1][i] = in[0][i] * -state.gain;
        }
    }
};

extern "C" {
volatile int rack_result[36];
void rack_done() { rack_result[35] = 1; }
unsigned ticks();
int released();
}

static float src[2][16], dst[2][16];
static float coeff[49], frame[50];
static fx *volatile slot;

int main() {
    float *in[] = {src[0], src[1]}, *out[] = {dst[0], dst[1]};
    for (int i = 0; i < 16; ++i) {
        src[0][i] = 4096.f * (i + 2);
        src[1][i] = -2048.f * (i + 1);
    }
    slot = new (std::nothrow) fxKernel<Gain>(0, in, out, 2);
    if (!slot) return 1;
    if (new (std::nothrow) fxKernel<Gain>(0, in, out, 2)) return 2;
    coeff[0] = 48000.f;
    coeff[48] = 0.75f;
    for (int p = 1; p >= 0; --p) {
        int n = x32FxPart(frame, coeff, 49, 17, p);
        slot->rxData(frame, n);
        if (p && slot->lastTransferId()) return 3;
    }
    slot->process();
    unsigned start = ticks();
    slot->process();
    rack_result[0] = ticks() - start;
    rack_result[1] = slot->lastTransferId();
    rack_result[2] = sizeof(fxKernel<Gain>);
    for (int c = 0; c < 2; ++c)
        for (int i = 0; i < 16; ++i) rack_result[3 + c*16 + i] = (int)dst[c][i];
    for (int i = 0; i < 16; ++i)
        if (dst[0][i] != src[1][i] * .75f || dst[1][i] != -src[0][i] * .75f) return 4;
    delete slot;
    if (!released()) return 5;
    rack_done();
    return rack_result[1] == 17 ? 73 : 6;
}
