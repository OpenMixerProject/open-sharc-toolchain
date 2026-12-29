// SPDX-License-Identifier: GPL-3.0-or-later
// Run the same controller packets through the native and SHARC factories.
#ifdef HOST_REFERENCE
#include <sys/mman.h>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#undef M_PI
#endif
#include "fxFactory.h"

float pm audioBuffer[2][MAX_CHAN][SAMPLES_IN_BUFFER];
sDsp dsp = {48000.f, {}, {}};
extern "C" {
#ifndef HOST_REFERENCE
extern volatile unsigned selection;
extern unsigned frames[], length, blocks;
unsigned ticks();
#endif
volatile int samples[98];
}

#ifdef HOST_REFERENCE
int main(int argc, char **argv) {
    if (argc != 4) return 1;
    unsigned selection = atoi(argv[1]), blocks = atoi(argv[2]), frames[512];
    FILE *f = fopen(argv[3], "rb");
    if (!f) return 2;
    unsigned length = fread(frames, 4, 512, f);
    fclose(f);
    void *base = (void *)SDRAM_AUDIO_START;
    if (mmap(base, SDRAM_AUDIO_SIZE_BYTE, PROT_READ | PROT_WRITE,
             MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != base) return 3;
#else
int main() {
#endif
    float *in[2], *out[6];
    for (int c = 0; c < 6; ++c) out[c] = audioBuffer[TAP_OUTPUT][c];
    for (int c = 0; c < 2; ++c) in[c] = audioBuffer[TAP_INPUT][c];
    fx *slot = fxCreate(selection, 0, in, out, 2);
    if (!slot) return 4;
    if (slot->getType() != selection) return 8;
    slot->setSampleRate(48000.f);
    for (unsigned i = 0; i < length;) {
        unsigned n = frames[i++];
        if (!n || n > 50 || n > length - i) return 5;
        float packet[50];
        memcpy(packet, frames + i, n * sizeof(float));
        slot->rxData(packet, n);
        i += n;
    }
    samples[1] = slot->lastTransferId();
    for (unsigned b = 0; b < blocks; ++b) {
        for (int n = 0; n < 16; ++n) {
            in[0][n] = ((int)((b * 11 + n * 7) % 31) - 15) * 8388608.f;
            in[1][n] = ((int)((b * 3 + n * 5) % 23) - 11) * 4194304.f;
        }
#ifndef HOST_REFERENCE
        unsigned start = ticks();
#endif
        slot->process();
#ifndef HOST_REFERENCE
        samples[0] = ticks() - start;
#endif
    }
    int channels = selection == FX_MATRIXUPMIXER ? 6 : 2;
    for (int c = 0; c < channels; ++c)
        for (int n = 0; n < 16; ++n) {
            float value = out[c][n];
            if (!(value >= -2147483648.f && value < 2147483648.f)) return 6;
            samples[2 + 16*c + n] = (int)value;
        }
    delete slot;
#ifdef HOST_REFERENCE
    for (int i = 1; i < 2 + channels*16; ++i) printf("%d ", samples[i]);
    puts("");
    return 0;
#else
    void *all = malloc(4094);
    if (!all) return 7;
    free(all);
    return 73;
#endif
}
