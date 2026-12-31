// SPDX-License-Identifier: GPL-3.0-or-later
#include <stdint.h>
#include <stdio.h>

#if !defined(__SHARC__) || !defined(__ADSP2137x__) || defined(__i386__)
#error Wrong target macros
#endif
static_assert(__CHAR_BIT__ == 32 && __SIZEOF_DOUBLE__ == sizeof(double));
static_assert(__SIZEOF_POINTER__ == sizeof(void*) && __SIZEOF_LONG_LONG__ == sizeof(long long));
struct alignas(8) Pair { int x, y; };
static_assert(alignof(Pair) == 8 && sizeof(Pair) == 8);

extern "C" int check_layout(volatile int *, volatile int *, unsigned, unsigned, unsigned);
volatile int prefix __attribute__((section(".data3")));
alignas(16) volatile int buffer[4] __attribute__((section(".data3")));
// An unused part of block 1 in this small ADSP-21371 test image.
static volatile int *const base = (volatile int*)0xb9000;
extern "C" __attribute__((section(".text.read_word"), noinline)) int read_word() {
    return base[1];
}

constexpr int tag(int) { return 0; }
constexpr int tag(char) { return 1; }
constexpr int tag(signed char) { return 2; }
constexpr int tag(unsigned char) { return 3; }
static_assert(tag('a') == 1 && tag((signed char)0) == 2 && tag((unsigned char)0) == 3);

volatile long long wide = 4294967296LL, divisor = 3;
__attribute__((noinline)) long long half(long long x) { return x >> 1; }
template<class T> __attribute__((noinline)) int distance(T *a, T *b) { return a - b; }
volatile int offset = 3;
float pm samples[4];
volatile unsigned requested;
struct Slot {
    int data[7];
    static void *operator new(size_t n) noexcept { requested = n; return nullptr; }
};

int main() {
    if (new Slot || requested != sizeof(Slot)) return 10;
    Slot::operator new(28);
    if (requested != 28) return 11;
    float a[2];
    if ((uintptr_t)(a + 1) - (uintptr_t)a != 1) return 1;
    long long x = wide, y = divisor;
    if (x < y || -x >= -y) return 2;
    if (half(x) != 2147483648LL || half(-x) != -2147483648LL) return 3;
    if (-x / y != -1431655765LL || -x % y != -1) return 4;
    alignas(16) volatile int local[4];
    if (!check_layout(buffer, local, __CHAR_BIT__, __SIZEOF_DOUBLE__, __SIZEOF_POINTER__)) return 5;
    Pair pairs[4];
    if (distance(buffer + offset, buffer) != 3 || distance(pairs, pairs + offset) != -3) return 6;
    const float pm *p = samples + offset;
    if ((uintptr_t)p - (uintptr_t)samples != 3 || (uintptr_t)&samples[1] - (uintptr_t)samples != 1) return 7;
    if ((uintptr_t)((float*)0x80000 + 1) != 0x80001) return 8;
    unsigned start, end;
    asm volatile("%0 = EMUCLK;" : "=r"(start));
    asm("nop;");
    asm volatile("%0 = EMUCLK;" : "=r"(end));
    if (end - start < 2) return 9;
    return read_word();
}
