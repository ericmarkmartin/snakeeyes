#define Py_LIMITED_API 0x030D0000
#include <Python.h>

// snakeeyes-variadic PySys_FormatStdout(PyObject *)
// snakeeyes-variadic PySys_FormatStderr(PyObject *)
// snakeeyes-variadic PySys_FormatStdout(PyObject *, PyObject *, Py_ssize_t)
// snakeeyes-variadic PySys_FormatStderr(PyObject *, PyObject *, Py_ssize_t)

void client_out(const char *fmt, PyObject *item)
{
    PySys_FormatStdout(fmt, item);
}

void client_err(const char *fmt, PyObject *item)
{
    PySys_FormatStderr(fmt, item);
}

void client_out_fields(const char *fmt, PyObject *x, PyObject *y, Py_ssize_t index)
{
    PySys_FormatStdout(fmt, x, y, index);
}

void client_err_fields(const char *fmt, PyObject *x, PyObject *y, Py_ssize_t index)
{
    PySys_FormatStderr(fmt, x, y, index);
}

PyObject *client_capture(const char *receiver, PyObject *value)
{
    PySys_FormatStdout(receiver, value);
    return PyErr_GetRaisedException();
}
