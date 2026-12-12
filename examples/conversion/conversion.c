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
