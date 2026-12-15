#define Py_LIMITED_API 0x030D0000
#include <Python.h>

// snakeeyes-variadic Py_BuildValue(const char *) as bytes
PyObject *client_string(const char *fmt, const char *source)
{
    return Py_BuildValue(fmt, source);
}

// snakeeyes-variadic Py_BuildValue(const char *, Py_ssize_t) as counted
PyObject *client_counted(const char *fmt, const char *source, Py_ssize_t n)
{
    return Py_BuildValue(fmt, source, n);
}

// snakeeyes-variadic Py_BuildValue(wchar_t *) as wide
PyObject *client_wide(const char *fmt, wchar_t *source)
{
    return Py_BuildValue(fmt, source);
}

// snakeeyes-variadic Py_BuildValue(wchar_t *, Py_ssize_t) as counted_wide
PyObject *client_counted_wide(const char *fmt, wchar_t *source, Py_ssize_t n)
{
    return Py_BuildValue(fmt, source, n);
}
