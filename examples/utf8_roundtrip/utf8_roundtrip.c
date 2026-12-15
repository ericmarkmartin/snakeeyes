#define Py_LIMITED_API 0x030D0000
#include <Python.h>

/* Decode the bytes object itself, including any embedded NUL bytes. */
PyObject *client_from_utf8(PyObject *receiver)
{
    return PyUnicode_FromEncodedObject(receiver, NULL, NULL);
}

PyObject *client_roundtrip(PyObject *receiver)
{
    PyObject *temporary = PyUnicode_AsUTF8String(receiver);
    if (temporary) {
        PyObject *result = client_from_utf8(temporary);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
