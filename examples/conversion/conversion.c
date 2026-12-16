#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_index(PyObject *receiver)
{
    return PyNumber_Index(receiver);
}

PyObject *client_long(PyObject *receiver)
{
    return PyNumber_Long(receiver);
}

PyObject *client_float(PyObject *receiver)
{
    return PyNumber_Float(receiver);
}

PyObject *client_to_base(PyObject *receiver, int index)
{
    return PyNumber_ToBase(receiver, index);
}

Py_ssize_t client_number_ssize(PyObject *receiver, PyObject *value)
{
    return PyNumber_AsSsize_t(receiver, value);
}

PyObject *client_base_roundtrip(PyObject *receiver, int index)
{
    PyObject *temporary = PyNumber_ToBase(receiver, index);
    if (temporary) {
        const char *bytes = PyUnicode_AsUTF8AndSize(temporary, NULL);
        if (bytes) {
            PyObject *result = PyLong_FromString(bytes, NULL, 0);
            Py_DecRef(temporary);
            return result;
        }
        Py_DecRef(temporary);
    }
    return NULL;
}

/* One retry. Both conversion and clearing can change the receiver's
 * effective methods, so the second call performs a fresh lookup. */
PyObject *client_long_retry(PyObject *receiver)
{
    PyObject *item = PyNumber_Long(receiver);
    if (item) {
        return item;
    }
    PyErr_Clear();
    return PyNumber_Long(receiver);
}
