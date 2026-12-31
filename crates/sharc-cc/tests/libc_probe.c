// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: MIT
/* Shared target probe. Stop at probe_done and read the words of probe_result. */
#include <assert.h>
#include <limits.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

volatile int probe_result[18];
volatile float sample = -6.5f;

void probe_done(void) {}

int main(void)
{
    char s[6] = "abcd";
    unsigned words[3] = { 1, 2, 3 };
    unsigned *p;
    int e, calls = 0;
    char *end;
    probe_result[0] = CHAR_BIT;
    probe_result[1] = sizeof words;
    memset(words + 1, 0x12345678, 1);
    probe_result[2] = words[1];
    probe_result[3] = words[2];
    memmove(s + 1, s, strlen(s) + 1);
    probe_result[4] = strcmp(s, "aabcd") == 0;
    probe_result[5] = strchr(s, 'c') - s;
    probe_result[6] = strtol(" -0x2az", &end, 0);
    probe_result[7] = *end;
    probe_result[8] = abs(atoi("-37"));
    probe_result[9] = (int)(frexpf(sample, &e) * 16);
    probe_result[10] = e;
    assert(++calls == 1);
    probe_result[11] = calls;
    probe_result[12] = (int)ldexpf(sample, 2);
    probe_result[13] = (int)(fmodf(sample, 2.0f) * 2);
    probe_result[14] = (int)floorf(sample);
    probe_result[15] = strncmp(s, "aac", 2) == 0;
    p = calloc(3, sizeof *p);
    if (p) {
        probe_result[16] = p[0] == 0 && p[2] == 0;
        memcpy(p, words, sizeof words);
        probe_result[17] = p[1];
        free(p);
    }
    probe_done();
    return 0;
}
