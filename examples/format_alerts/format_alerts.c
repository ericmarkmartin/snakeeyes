#define Py_LIMITED_API 0x030D0000
#include <Python.h>

// snakeeyes-variadic PyErr_Format(PyObject *)
// snakeeyes-variadic PyErr_Format(PyObject *, PyObject *, Py_ssize_t)
// snakeeyes-variadic PyErr_WarnFormat(PyObject *)
// snakeeyes-variadic PyErr_WarnFormat(PyObject *, PyObject *, Py_ssize_t)
// snakeeyes-variadic PyErr_ResourceWarning(PyObject *)

PyObject *client_one(PyObject *cls, const char *fmt, PyObject *item)
{
    return PyErr_Format(cls, fmt, item);
}

PyObject *client_fields(PyObject *cls, const char *fmt, PyObject *first,
                        PyObject *second, Py_ssize_t index)
{
    return PyErr_Format(cls, fmt, first, second, index);
}

PyObject *client_list(PyObject *cls, const char *fmt, va_list args)
{
    return PyErr_FormatV(cls, fmt, args);
}

PyObject *client_capture(PyObject *receiver, const char *key, PyObject *value)
{
    PyErr_Format(receiver, key, value);
    return PyErr_GetRaisedException();
}

int client_warning(PyObject *category, Py_ssize_t level, const char *fmt, PyObject *item)
{
    return PyErr_WarnFormat(category, level, fmt, item);
}

int client_warning_fields(PyObject *category, Py_ssize_t level, const char *fmt,
                          PyObject *first, PyObject *second, Py_ssize_t index)
{
    return PyErr_WarnFormat(category, level, fmt, first, second, index);
}

int client_resource(PyObject *source, Py_ssize_t level, const char *fmt, PyObject *item)
{
    return PyErr_ResourceWarning(source, level, fmt, item);
}
