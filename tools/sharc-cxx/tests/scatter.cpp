// SPDX-License-Identifier: GPL-3.0-or-later
#include <string.h>

__attribute__((noinline)) void copyRows(float *dst, const float *src, int n) {
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            memcpy(dst + 6*(n*i+j), src + 5*(n*j+i), 5*sizeof(float));
}

struct FilterLine { float *data; int length, head, delay; float state; };

__attribute__((noinline)) void scatter(FilterLine *lines, float *src, float *in, float *coeff, float bias) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 4; ++i) {
        auto &line = lines[i];
        float old = line.state;
        line.state = old + coeff[0] * ((src[i] - bias) - old);
        int pos = line.head;
        line.data[pos] = in[i] + line.state * coeff[1];
        line.head = pos + 1 == line.length ? 0 : pos + 1;
    }
}

struct DelayLine { float *data; int length, head, delay; };

__attribute__((noinline)) float gather(DelayLine *lines, float *out) {
    float sum = 3.f;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 5; ++i) {
        int tail = lines[i].head - lines[i].delay;
        if (tail < 0) tail += lines[i].length;
        out[i] = lines[i].data[tail];
        sum += out[i];
    }
    return sum;
}

__attribute__((noinline)) void delayRamp(float *ring, const float *in, float *out, int head, int tail,
                                         float gain, float step) {
    for (int i = 0; i < 8; ++i) {
        ring[head] = in[i];
        gain += step;
        out[i] = ring[tail] * gain;
        if (++head >= 5) head = 0;
        if (++tail >= 5) tail = 0;
    }
}

__attribute__((noinline)) void interleave(float *dst, const float *src) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 5; ++i) {
        dst[2*i] = src[i];
        dst[2*i+1] = src[11+i];
    }
}

int checkDelays() {
    // Each wrapped read can see a preceding write into the same ring.
    float ring[] = {1, 2, 4, 8, 16};
    DelayLine lines[] = {{ring,5,0,1}, {ring,5,1,1}, {ring,5,4,1}, {ring,5,0,3}, {ring,5,4,0}};
    if (gather(lines, ring) != 67.f || ring[0] != 16 || ring[1] != 16 ||
        ring[2] != 8 || ring[3] != 8 || ring[4] != 16) return 46;
    for (int delay = 0; delay <= 3; ++delay) {
        float history[5] = {}, block[] = {1,2,3,4,5,6,7,8};
        delayRamp(history, block, block, 4, 4-delay, -1.f, .25f);
        for (int i = 0; i < 8; ++i) {
            float sample = i < delay ? 0.f : i-delay+1;
            if (block[i] != sample * ((i+1)*.25f-1.f)) return 44;
        }
    }
    return 0;
}

template<int Offset> __attribute__((noinline)) void mix(float *p) {
    static const float weights[] = {1,2,3,4, -1,1,-1,1};
    float *out = p + Offset;
#pragma clang loop unroll(disable)
    for (int row = 0; row < 4; ++row) {
        float *x = p + 5*row;
        float a = weights[row], b = weights[4+row];
#pragma clang loop unroll(disable)
        for (int i = 0; i < 5; ++i) {
            out[10+i] = x[i] + out[10+i];
            out[i] += a*x[i];
            out[5+i] += b*x[i];
        }
    }
}

template<int Gap> __attribute__((noinline)) void fill(float *p, float value) {
    float *middle = p + 5, *last = middle + 5 + Gap;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 5; ++i) {
        last[i] = value;
        p[i] = value;
        middle[i] = value;
    }
}

struct Line { float *data; int length, head, delay; };
__attribute__((noinline)) void exchange(Line *lines, float *samples) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 4; ++i) {
        auto &line = lines[i];
        int head = line.head;
        line.data[head] = samples[i];
        int tail = head - line.delay;
        if (tail < 0) tail += line.length;
        samples[i] = line.data[tail];
        line.head = head + 1 == line.length ? 0 : head + 1;
    }
}

__attribute__((noinline)) float blockPeak(const float *p, float peak) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 8; ++i) {
        float sample = __builtin_fabsf(p[i]);
        if (sample > peak) peak = sample;
    }
    return peak;
}

int main() {
    float rows[24] = {}, input[20];
    for (int i = 0; i < 20; ++i) input[i] = i + 1;
    copyRows(rows, input, 2);
    for (int i = 0; i < 4; ++i) {
        if (rows[6*i+5] != 0) return 58;
        for (int j = 0; j < 5; ++j)
            if (rows[6*i+j] != 10*(i%2) + 5*(i/2) + j + 1) return 59;
    }
    float peaks[] = {-7, 1, __builtin_bit_cast(float, 0x7fc00000u), 2, -3, 0, 1, -9, 99};
    if (blockPeak(peaks, 1) != 9 || blockPeak(peaks, 10) != 10) return 56;
    peaks[7] = -1;
    if (blockPeak(peaks, 1) != 7) return 57;
    float ring[] = {1, 2, 3}, samples[] = {4, 5, 6, 7};
    Line lines[] = {{ring,3,2,0}, {ring,3,0,1}, {ring,3,1,1}, {ring,3,2,1}};
    exchange(lines, samples);
    for (int i = 0; i < 4; ++i)
        if (samples[i] != (i ? i+3 : 4) || lines[i].head != i%3) return 54;
    if (ring[0] != 5 || ring[1] != 6 || ring[2] != 7) return 55;
    float p[35];
    p[15] = 7;
    fill<0>(p, -3.f);
    for (int i = 0; i < 15; ++i)
        if (p[i] != -3.f) return 51;
    if (p[15] != 7) return 52;
    fill<1>(p, 2.f);
    for (int i = 0; i < 16; ++i)
        if (p[i] != (i == 10 ? -3.f : 2.f)) return 53;
    for (int i = 0; i < 35; ++i) p[i] = i+1;
    mix<20>(p);
    for (int i = 0; i < 5; ++i)
        if (p[20+i] != 131+11*i || p[25+i] != 36+i || p[30+i] != 65+5*i) return 49;
    // One word of overlap: the first output becomes the last input.
    mix<19>(p);
    if (p[19] != 130 || p[33] != 80+5+10+15+130) return 50;
    // The second plane has six words of padding before it. Writes to the
    // first plane feed later reads when interleaving in place.
    float data[16];
    for (int i = 0; i < 16; ++i) data[i] = i + 1;
    interleave(data, data);
    const float want[] = {1,12,12,13,12,14,13,15,12,16,11,12,13,14,15,16};
    for (int i = 0; i < 16; ++i)
        if (data[i] != want[i]) return 48;
    // Each write supplies the next filter's input. The third head wraps.
    float src[] = {3, 5, 7, 9}, in[] = {2, 3, 4, 5}, coeff[] = {.5f, 2.f};
    FilterLine filters[] = {{src,4,1,0,2}, {src,4,2,0,1}, {src,4,3,0,0}, {src,4,0,0,-1}};
    scatter(filters, src, in, coeff, 1.f);
    for (int i = 0; i < 4; ++i)
        if (src[(i+1)%4] != 6+3*i || filters[i].state != 2+i || filters[i].head != (i+2)%4) return 47;
    if (int error = checkDelays()) return error;
    return 73;
}
