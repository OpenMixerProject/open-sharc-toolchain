// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
#include <stdlib.h>

/* Same exit mailbox and idle loop as returning from main in crt0.s. */
extern volatile int _sharc_exit_code;

// TRLC-LINKS: REQ-TC-1646
_Noreturn void _Exit(int status)
{
    _sharc_exit_code = status;
    for (;;)
        __builtin_idle();
}

// TRLC-LINKS: REQ-TC-1646
_Noreturn void exit(int status) { _Exit(status); }
// TRLC-LINKS: REQ-TC-1646
_Noreturn void abort(void) { _Exit(EXIT_FAILURE); }
