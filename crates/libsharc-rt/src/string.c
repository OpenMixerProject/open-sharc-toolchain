// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt: the string functions of <string.h>; the memory functions are in rt.c. */

// Assembly implementations of strlen, strcmp and strcpy for REQ-TC-475.
unsigned strlen(const char *);
int strcmp(const char *, const char *);
char *strcpy(char *, const char *);

/* Post-increment one word at a time: unlike counted copies, these must never
 * fetch a second lane past a terminator. M6 and M14 are the ABI's +1 modifiers. */
asm(
"    .global _strlen;\n"
"    .type _strlen, @function;\n"
"_strlen:\n"
"    I4 = R4;\n"
"    R4 = R4 + 1;\n"
".Llen_word:\n"
"    R1 = DM(I4, M6);\n"
"    R1 = PASS R1;\n"
"    IF NE JUMP .Llen_word;\n"
"    R0 = I4;\n"
"    R0 = R0 - R4;\n"
"    JUMP __sharc_restore_r0;\n"
"    .size _strlen, . - _strlen;\n"
"    .global _strcmp;\n"
"    .type _strcmp, @function;\n"
"_strcmp:\n"
"    I4 = R4;\n"
"    I13 = R8;\n"
"    R0 = 0;\n"
".Lstrcmp_word:\n"
"    R1 = DM(I4, M6), R2 = PM(I13, M14);\n"
"    COMPU(R1, R2);\n"
"    IF NE JUMP .Lstrcmp_diff;\n"
"    R1 = PASS R1;\n"
"    IF NE JUMP .Lstrcmp_word;\n"
"    JUMP __sharc_restore_r0;\n"
".Lstrcmp_diff:\n"
"    R0 = 1;\n"
"    IF LT R0 = -R0;\n"
"    JUMP __sharc_restore_r0;\n"
"    .size _strcmp, . - _strcmp;\n"
"    .global _strcpy;\n"
"    .type _strcpy, @function;\n"
"_strcpy:\n"
"    I4 = R8;\n"
"    I13 = R4;\n"
"    R0 = R4;\n"
".Lstrcpy_word:\n"
"    R1 = DM(I4, M6);\n"
"    R1 = PASS R1, PM(I13, M14) = R1;\n"
"    IF NE JUMP .Lstrcpy_word;\n"
"    JUMP __sharc_restore_r0;\n"
"    .size _strcpy, . - _strcpy;\n"
);
