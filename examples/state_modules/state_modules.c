#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_find(PyModuleDef *receiver)
{
    return PyState_FindModule(receiver);
}

int client_add(PyObject *receiver, PyModuleDef *value)
{
    return PyState_AddModule(receiver, value);
}

int client_remove(PyModuleDef *receiver)
{
    return PyState_RemoveModule(receiver);
}

PyObject *client_retain(PyModuleDef *receiver)
{
    return (Py_XNewRef)(PyState_FindModule(receiver));
}
