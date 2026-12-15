#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_decode(const char *input, Py_ssize_t size, const char *errors,
                        Py_ssize_t unicode, const char *recode)
{
    return PyBytes_DecodeEscape(input, size, errors, unicode, recode);
}

PyObject *client_strict(const char *receiver, Py_ssize_t index)
{
    return PyBytes_DecodeEscape(receiver, index, NULL, 0L, NULL);
}
