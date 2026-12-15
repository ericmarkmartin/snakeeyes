#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyUnicode_FromFormat(const char *)
// snakeeyes-variadic PyBytes_FromFormat(const char *)

PyObject *client_unicode(const char *receiver, const char *value)
{
    return PyUnicode_FromFormat(receiver, value);
}

PyObject *client_unicode_v(const char *receiver, va_list value)
{
    return PyUnicode_FromFormatV(receiver, value);
}

PyObject *client_bytes(const char *receiver, const char *value)
{
    return PyBytes_FromFormat(receiver, value);
}

PyObject *client_bytes_v(const char *receiver, va_list value)
{
    return PyBytes_FromFormatV(receiver, value);
}

/* Return an owned error on failure, NULL on success. */
PyObject *client_check(const char *receiver, const char *value)
{
    Py_DecRef(PyUnicode_FromFormat(receiver, value));
    return PyErr_GetRaisedException();
}
