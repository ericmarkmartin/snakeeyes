#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_add(PyObject *receiver, PyMethodDef *value)
{
    return PyModule_AddFunctions(receiver, value);
}

PyObject *client_error(PyObject *receiver, PyMethodDef *value)
{
    PyModule_AddFunctions(receiver, value);
    return PyErr_GetRaisedException();
}
