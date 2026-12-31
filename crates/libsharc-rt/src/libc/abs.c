// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* C11 7.22.6.1: the result must be representable in the argument type. */
// TRLC-LINKS: REQ-TC-1646
int abs(int x) { return x < 0 ? -x : x; }
// TRLC-LINKS: REQ-TC-1646
long labs(long x) { return x < 0 ? -x : x; }
// TRLC-LINKS: REQ-TC-1646
long long llabs(long long x) { return x < 0 ? -x : x; }
