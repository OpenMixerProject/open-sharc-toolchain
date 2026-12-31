// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* C11 7.24. Keep the additional functions out of the always-linked runtime. */
#include <string.h>

// TRLC-LINKS: REQ-TC-1646
void *memchr(const void *s, int c, size_t n)
{
    const unsigned char *p = s;
    for (; n; --n, ++p)
        if (*p == (unsigned char)c)
            return (void *)p;
    return NULL;
}

// TRLC-LINKS: REQ-TC-1646
int strncmp(const char *a, const char *b, size_t n)
{
    for (; n; --n, ++a, ++b) {
        if (*a != *b)
            return (unsigned char)*a < (unsigned char)*b ? -1 : 1;
        if (!*a)
            break;
    }
    return 0;
}

// TRLC-LINKS: REQ-TC-1646
char *strncpy(char *restrict d, const char *restrict s, size_t n)
{
    char *p = d;
    while (n && *s) {
        *p++ = *s++;
        --n;
    }
    memset(p, 0, n);
    return d;
}

// TRLC-LINKS: REQ-TC-1646
char *strcat(char *restrict d, const char *restrict s)
{
    strcpy(d + strlen(d), s);
    return d;
}

// TRLC-LINKS: REQ-TC-1646
char *strncat(char *restrict d, const char *restrict s, size_t n)
{
    char *p = d + strlen(d);
    while (n-- && *s)
        *p++ = *s++;
    *p = 0;
    return d;
}

// TRLC-LINKS: REQ-TC-1646
char *strchr(const char *s, int c)
{
    while (*s && *s != (char)c)
        ++s;
    return *s == (char)c ? (char *)s : NULL;
}

// TRLC-LINKS: REQ-TC-1646
char *strrchr(const char *s, int c)
{
    char *last = NULL;
    do {
        if (*s == (char)c)
            last = (char *)s;
    } while (*s++);
    return last;
}

// TRLC-LINKS: REQ-TC-1646
char *strstr(const char *s, const char *needle)
{
    size_t n = strlen(needle);
    if (!n)
        return (char *)s;
    for (; *s; ++s)
        if (!strncmp(s, needle, n))
            return (char *)s;
    return NULL;
}

// TRLC-LINKS: REQ-TC-1646
size_t strspn(const char *s, const char *accept)
{
    size_t n = 0;
    while (s[n] && strchr(accept, s[n]))
        ++n;
    return n;
}

// TRLC-LINKS: REQ-TC-1646
size_t strcspn(const char *s, const char *reject)
{
    size_t n = 0;
    while (s[n] && !strchr(reject, s[n]))
        ++n;
    return n;
}

// TRLC-LINKS: REQ-TC-1646
char *strpbrk(const char *s, const char *accept)
{
    s += strcspn(s, accept);
    return *s ? (char *)s : NULL;
}

// TRLC-LINKS: REQ-TC-1646
char *strtok(char *restrict s, const char *restrict delim)
{
    static char *next;
    if (!s)
        s = next;
    if (!s)
        return NULL;
    s += strspn(s, delim);
    next = strpbrk(s, delim);
    if (next)
        *next++ = 0;
    return *s ? s : NULL;
}
