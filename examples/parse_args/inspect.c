#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stdarg.h>
#include <stdlib.h>

extern int client_tuple_v(PyObject *, const char *, va_list);

static int forward(PyObject *args, const char *fmt, PyObject **first, ...)
{
    va_list ap;
    va_start(ap, first);
    int rc = client_tuple_v(args, fmt, ap);
    /* The pinned PyArg_VaParse makes its own va_copy. */
    if (va_arg(ap, PyObject **) != first)
        abort();
    va_end(ap);
    return rc;
}

int inspect_pair(PyObject *args, const char *fmt, PyObject **first, PyObject **second)
{
    return forward(args, fmt, first, first, second);
}
