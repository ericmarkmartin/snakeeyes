#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_frozen(PyObject *receiver)
{
    return PyImport_ImportFrozenModuleObject(receiver);
}

int client_frozen_bytes(const char *receiver)
{
    return PyImport_ImportFrozenModule(receiver);
}

PyObject *client_load(PyObject *receiver)
{
    if (PyImport_ImportFrozenModuleObject(receiver) == 1)
        return PyImport_GetModule(receiver);
    return NULL;
}
