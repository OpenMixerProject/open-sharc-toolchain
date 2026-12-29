// SPDX-License-Identifier: GPL-3.0-or-later
extern float process(float);
extern int released(void);
static int trace;
void event(int n) { trace = 10 * trace + n; }
int main(void) {
    float result = process(4.f);
    return trace == 1234 && released() && result > .24999f && result < .25001f ? 73 : 1;
}
