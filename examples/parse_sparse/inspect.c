#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stdarg.h>
#include <stdlib.h>

extern int client_sparse_v(PyObject *, PyObject *, const char *, char *const *, va_list);

static int forward(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                   Py_buffer *first, ...)
{
    va_list ap;
    va_start(ap, first);
    int rc = client_sparse_v(args, kwargs, fmt, names, ap);
    if (va_arg(ap, Py_buffer *) != first)
        abort();
    va_end(ap);
    return rc;
}

int inspect_sparse(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                   Py_buffer *view, PyObject **middle, int *flag)
{
    return forward(args, kwargs, fmt, names, view, view, middle, flag);
}

int inspect_sparse_type(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                        Py_buffer *view, PyTypeObject *cls, PyObject **middle, int *flag)
{
    return forward(args, kwargs, fmt, names, view, view, cls, middle, flag);
}
