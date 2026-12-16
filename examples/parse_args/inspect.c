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

extern PyObject *client_build_pair_and_hold(const char *, PyObject *, const char *);

PyObject *inspect_build_pair(int transfers, PyObject *item, const char *format)
{
    /* One retained input may justify both O words. Give each N a
       separate occurrence, including when both words alias. */
    if (transfers & 1)
        Py_IncRef(item);
    if (transfers & 2)
        Py_IncRef(item);
    const char *formats[4] = {"(OO)", "(NO)", "(ON)", "(NN)"};
    return client_build_pair_and_hold(formats[transfers & 3], item, format);
}

PyObject *inspect_move_fresh_pair(PyObject *factory)
{
    PyObject *item = PyObject_CallNoArgs(factory);
    if (!item)
        return NULL;
    Py_IncRef(item);
    return client_build_pair_and_hold("(NN)", item, "|O:made_pair");
}

extern int client_read_and_drop(PyObject *, const char *, PyObject **, PyObject **);

int inspect_read_and_drop(PyObject *factory, const char *fmt,
                          PyObject **first, PyObject **second)
{
    PyObject *args = PyObject_CallNoArgs(factory);
    if (!args)
        return 0;
    return client_read_and_drop(args, fmt, first, second);
}

extern PyObject *client_keep_first(PyObject *, const char *, PyObject **, PyObject **);

PyObject *inspect_keep_first(PyObject *factory, const char *fmt,
                             PyObject **first, PyObject **second)
{
    PyObject *args = PyObject_CallNoArgs(factory);
    if (!args)
        return NULL;
    return client_keep_first(args, fmt, first, second);
}

extern PyObject *client_keep_or_self(PyObject *, const char *, PyObject **, PyObject **);

PyObject *inspect_keep_self(PyObject *factory, const char *fmt,
                            PyObject **first, PyObject **second)
{
    PyObject *args = PyObject_CallNoArgs(factory);
    if (!args)
        return NULL;
    return client_keep_or_self(args, fmt, first, second);
}


extern int client_first_status(PyObject *, const char *, PyObject **, PyObject **);

int inspect_first_status(PyObject *factory, const char *fmt,
                         PyObject **first, PyObject **second, int *recorded)
{
    PyObject *args = PyObject_CallNoArgs(factory);
    if (!args)
        return -1;
    int status = client_first_status(args, fmt, first, second);
    *recorded = status;
    return status;
}
