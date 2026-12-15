#define Py_LIMITED_API 0x030D0000
#include <Python.h>

// snakeeyes-variadic Py_BuildValue(int) as int
PyObject *client_build_int(const char *fmt, int value)
{
    return Py_BuildValue(fmt, value);
}

int client_roundtrip(const char *fmt, int value)
{
    PyObject *temporary = client_build_int(fmt, value);
    if (temporary) {
        int result = PyLong_AsInt(temporary);
        Py_DecRef(temporary);
        return result;
    }
    return -1;
}

// snakeeyes-variadic Py_BuildValue(unsigned int) as uint
PyObject *client_build_uint(const char *fmt, unsigned int value)
{
    return Py_BuildValue(fmt, value);
}

// snakeeyes-variadic Py_BuildValue(long) as long
PyObject *client_build_long(const char *fmt, long value)
{
    return Py_BuildValue(fmt, value);
}

// snakeeyes-variadic Py_BuildValue(unsigned long) as ulong
PyObject *client_build_ulong(const char *fmt, unsigned long value)
{
    return Py_BuildValue(fmt, value);
}

// snakeeyes-variadic Py_BuildValue(long long) as long_long
PyObject *client_build_long_long(const char *fmt, long long value)
{
    return Py_BuildValue(fmt, value);
}

// snakeeyes-variadic Py_BuildValue(unsigned long long) as ulong_long
PyObject *client_build_ulong_long(const char *fmt, unsigned long long value)
{
    return Py_BuildValue(fmt, value);
}
