#define Py_LIMITED_API 0x030D0000
#ifdef __cerb__
#define __cerbty_wchar_t int
#endif
#include <Python.h>
#ifndef __cerb__
_Static_assert(sizeof(wchar_t) == 4 && _Generic((wchar_t)0, int: 1, default: 0),
               "LocaleStrings requires 32-bit signed wchar_t");
#endif

wchar_t *client_decode(const char *receiver, size_t *value)
{
    return Py_DecodeLocale(receiver, value);
}

char *client_encode(const wchar_t *receiver, size_t *value)
{
    return Py_EncodeLocale(receiver, value);
}

char *client_roundtrip(const char *receiver)
{
    wchar_t *wide = Py_DecodeLocale(receiver, NULL);
    if (wide) {
        char *out = Py_EncodeLocale(wide, NULL);
        PyMem_RawFree(wide);
        return out;
    }
    return NULL;
}

void client_discard(const char *receiver)
{
    char *out = client_roundtrip(receiver);
    if (out) {
        PyMem_Free(out);
    }
}
