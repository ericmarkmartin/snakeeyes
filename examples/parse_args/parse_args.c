#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_Parse(PyObject **)
// snakeeyes-variadic PyArg_ParseTuple(PyObject **)
// snakeeyes-variadic PyArg_ParseTuple(PyObject **, PyObject **)
// snakeeyes-variadic PyArg_UnpackTuple(PyObject **, PyObject **)

int client_object(PyObject *args, const char *fmt, PyObject **out)
{
    return PyArg_Parse(args, fmt, out);
}

int client_tuple(PyObject *args, const char *fmt, PyObject **out)
{
    return PyArg_ParseTuple(args, fmt, out);
}

int client_pair(PyObject *args, const char *fmt, PyObject **first, PyObject **second)
{
    return PyArg_ParseTuple(args, fmt, first, second);
}

int client_tuple_v(PyObject *args, const char *fmt, va_list cursor)
{
    return PyArg_VaParse(args, fmt, cursor);
}

int client_unpack(PyObject *args, const char *name, Py_ssize_t min_count, Py_ssize_t max_count,
                  PyObject **first, PyObject **second)
{
    return PyArg_UnpackTuple(args, name, min_count, max_count, first, second);
}

PyObject *client_hold(PyObject *args, const char *fmt)
{
    PyObject *item;
    if (PyArg_ParseTuple(args, fmt, &item))
        return (Py_XNewRef)(item);
    return NULL;
}

/* With |O an omitted argument leaves item pointing at the input tuple.
   A supplied Python None overwrites it just like any other object. */
PyObject *client_optional_or_self(PyObject *args, const char *fmt)
{
    PyObject *item = args;
    if (PyArg_ParseTuple(args, fmt, &item))
        return (Py_XNewRef)(item);
    return NULL;
}
