#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(PyObject **)
// snakeeyes-variadic PyArg_ParseTuple(PyTypeObject *, PyObject **)
// snakeeyes-variadic PyArg_ParseTuple(PyTypeObject *, PyObject **, PyObject **)

int client_builtin(PyObject *args, const char *fmt, PyObject **out)
{
    return PyArg_ParseTuple(args, fmt, out);
}

int client_checked(PyObject *args, const char *fmt, PyTypeObject *target, PyObject **out)
{
    return PyArg_ParseTuple(args, fmt, target, out);
}

int client_checked_pair(PyObject *args, const char *fmt, PyTypeObject *target,
                        PyObject **first, PyObject **second)
{
    return PyArg_ParseTuple(args, fmt, target, first, second);
}

PyObject *client_checked_hold(PyObject *args, const char *fmt, PyTypeObject *target)
{
    PyObject *item;
    if (PyArg_ParseTuple(args, fmt, target, &item))
        return (Py_XNewRef)(item);
    return NULL;
}
