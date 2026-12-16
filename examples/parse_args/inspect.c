#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stdarg.h>
#include <stdlib.h>

extern int client_tuple_v(PyObject *, const char *, va_list);

static int forward(PyObject *args, const char *fmt, PyObject **first, PyObject **second, ...)
{
    va_list ap;
    va_start(ap, second);
    int rc = client_tuple_v(args, fmt, ap);
    /* The pinned PyArg_VaParse makes its own va_copy. */
    if (va_arg(ap, PyObject **) != first || va_arg(ap, PyObject **) != second)
        abort();
    va_end(ap);
    return rc;
}

int inspect_pair(PyObject *args, const char *fmt, PyObject **first, PyObject **second)
{
    return forward(args, fmt, first, second, first, second);
}

static int forward_mixed(PyObject *args, const char *fmt, int *flag, PyTypeObject *cls,
                         PyObject **item, ...)
{
    va_list ap;
    va_start(ap, item);
    int rc = client_tuple_v(args, fmt, ap);
    if (va_arg(ap, int *) != flag || va_arg(ap, PyTypeObject *) != cls ||
        va_arg(ap, PyObject **) != item)
        abort();
    va_end(ap);
    return rc;
}

int inspect_mixed(PyObject *args, const char *fmt, int *flag, PyTypeObject *cls, PyObject **item)
{
    return forward_mixed(args, fmt, flag, cls, item, flag, cls, item);
}

extern PyObject *client_build_and_hold(const char *, PyObject *, const char *);

/* Convert a borrowed test argument into the one owned occurrence that
   N consumes. Keep the choice of grouping separate from ownership. */
PyObject *inspect_build_transfer(int grouped, PyObject *item, const char *format)
{
    return client_build_and_hold(grouped ? "(N)" : "N", Py_NewRef(item), format);
}
