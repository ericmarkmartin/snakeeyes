#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_table(void)
{
    return PyImport_GetModuleDict();
}

PyObject *client_get(PyObject *receiver)
{
    return PyImport_GetModule(receiver);
}

PyObject *client_add(PyObject *receiver)
{
    return PyImport_AddModuleObject(receiver);
}

PyObject *client_add_bytes(const char *receiver)
{
    return PyImport_AddModule(receiver);
}

PyObject *client_add_ref(const char *receiver)
{
    return PyImport_AddModuleRef(receiver);
}

PyObject *client_get_or_add(PyObject *receiver)
{
    PyObject *hit = PyImport_GetModule(receiver);
    if (hit)
        return hit;
    if (PyErr_Occurred())
        return NULL;
    return (Py_XNewRef)(PyImport_AddModuleObject(receiver));
}
