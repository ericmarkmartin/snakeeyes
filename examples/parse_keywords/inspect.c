#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stdarg.h>
#include <stdlib.h>

extern int client_keywords_v(PyObject *, PyObject *, const char *, char *const *, va_list);

static int forward(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                   PyObject **first, ...)
{
    va_list ap;
    va_start(ap, first);
    int rc = client_keywords_v(args, kwargs, fmt, names, ap);
    if (va_arg(ap, PyObject **) != first)
        abort();
    va_end(ap);
    return rc;
}

int inspect_pair(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                 PyObject **first, PyObject **second)
{
    return forward(args, kwargs, fmt, names, first, first, second);
}
