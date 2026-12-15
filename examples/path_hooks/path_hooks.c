#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_get(PyObject *receiver)
{
    return PyImport_GetImporter(receiver);
}

PyObject *client_prime(PyObject *receiver)
{
    Py_DecRef(PyImport_GetImporter(receiver));
    return PyErr_Occurred();
}
