#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyErr_Format(const char *)
// snakeeyes-variadic PyErr_WarnFormat(const char *)
// snakeeyes-variadic PyErr_ResourceWarning(const char *)

PyObject *client_format(PyObject *receiver, const char *key, const char *value)
{
    return PyErr_Format(receiver, key, value);
}

PyObject *client_format_v(PyObject *receiver, const char *key, va_list value)
{
    return PyErr_FormatV(receiver, key, value);
}

int client_warn(PyObject *category, Py_ssize_t level, const char *format, const char *value)
{
    return PyErr_WarnFormat(category, level, format, value);
}

int client_resource(PyObject *source, Py_ssize_t level, const char *format, const char *value)
{
    return PyErr_ResourceWarning(source, level, format, value);
}

PyObject *client_capture(PyObject *receiver, const char *key, const char *value)
{
    PyErr_Format(receiver, key, value);
    return PyErr_GetRaisedException();
}


PyObject *client_warning_error(const char *receiver, const char *value)
{
    PyErr_WarnFormat(NULL, 1, receiver, value);
    return PyErr_GetRaisedException();
}
