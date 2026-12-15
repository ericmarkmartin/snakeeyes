#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_vprint(char *, size_t, const char *, va_list);

static int supply(char *target, size_t count, const char *format, ...)
{
    va_list values;
    va_start(values, format);
    int code = client_vprint(target, count, format, values);
    va_end(values);
    return code;
}

int inspect_vprint(char *target, size_t count, const char *format, const char *value)
{
    return supply(target, count, format, value);
}
