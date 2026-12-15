#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_compare(const char *receiver, const char *value)
{
    return PyOS_mystricmp(receiver, value);
}

int client_bounded(const char *left, const char *right, Py_ssize_t size)
{
    return PyOS_mystrnicmp(left, right, size);
}

long client_signed(const char *input, char **end, int base)
{
    return PyOS_strtol(input, end, base);
}

unsigned long client_unsigned(const char *input, char **end, int base)
{
    return PyOS_strtoul(input, end, base);
}

unsigned char client_delimiter(const char *receiver)
{
    char *end;
    PyOS_strtol(receiver, &end, 10);
    return *(unsigned char *)end;
}
