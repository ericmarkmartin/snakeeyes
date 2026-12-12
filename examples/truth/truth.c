#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_truth(PyObject *receiver)
{
    return PyObject_IsTrue(receiver);
}

int client_not(PyObject *receiver)
{
    return PyObject_Not(receiver);
}
