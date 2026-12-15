#define Py_LIMITED_API 0x030D0000
#include <Python.h>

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
