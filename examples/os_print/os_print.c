#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyOS_snprintf(const char *)

int client_print(char *target, size_t count, const char *format, const char *value)
{
    return PyOS_snprintf(target, count, format, value);
}

int client_vprint(char *target, size_t count, const char *format, va_list values)
{
    return PyOS_vsnprintf(target, count, format, values);
}


char client_terminated(char *receiver, const char *key, const char *value)
{
    PyOS_snprintf(receiver, 8UL, key, value);
    return receiver[7];
}
