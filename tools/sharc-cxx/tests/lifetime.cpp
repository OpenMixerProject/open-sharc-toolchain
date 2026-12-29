// SPDX-License-Identifier: GPL-3.0-or-later
#include <new>
#include <openaudiodsp/dsp/fastmath.h>

extern "C" void event(int);

template<class T> struct Tag { static constexpr int id = 1; };
template<> struct Tag<float> { static constexpr int id = 2; };

struct Base {
    Base() { event(Tag<int>::id); }
    virtual float apply(float) = 0;
    virtual ~Base() { event(4); }
};
struct Child : Base {
    Child() { event(Tag<float>::id); }
    float apply(float x) override { return dspReciprocal(x); }
    ~Child() override { event(3); }
};
static Base *volatile saved;

extern "C" float process(float x) {
    saved = new (std::nothrow) Child;
    if (!saved) return 0;
    float y = saved->apply(x);
    delete saved;
    return y;
}
