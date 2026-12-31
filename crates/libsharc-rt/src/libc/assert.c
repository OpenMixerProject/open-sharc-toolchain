// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
#define __SHARC_INTEGER_PRINTF__ 1
#include <stdio.h>
#include <stdlib.h>

// TRLC-LINKS: REQ-TC-1646
_Noreturn void __sharc_assert_fail(const char *expr, const char *file, int line, const char *func)
{
    printf("%s:%d: %s: assertion failed: %s\n", file, line, func, expr);
    abort();
}
