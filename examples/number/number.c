#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_positive(PyObject *receiver)
{
    return PyNumber_Positive(receiver);
}

PyObject *client_negative(PyObject *receiver)
{
    return PyNumber_Negative(receiver);
}

PyObject *client_absolute(PyObject *receiver)
{
    return PyNumber_Absolute(receiver);
}

PyObject *client_invert(PyObject *receiver)
{
    return PyNumber_Invert(receiver);
}

Py_hash_t client_hash(PyObject *receiver)
{
    return PyObject_Hash(receiver);
}

Py_hash_t client_unhashable(PyObject *receiver)
{
    return PyObject_HashNotImplemented(receiver);
}


/* Dispatch the second operation on the result of the first. */
PyObject *client_negate_positive(PyObject *receiver)
{
    PyObject *temporary = PyNumber_Positive(receiver);
    if (temporary) {
        PyObject *result = PyNumber_Negative(temporary);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
