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


/* A cached Py_None is a hit. A null pointer needs a separate
   indicator check before classifying it as an ordinary miss. */
int client_module_status(PyObject *receiver)
{
    PyObject *hit = PyImport_GetModule(receiver);
    if (hit) {
        Py_DecRef(hit);
        return 1;
    }
    if (PyErr_Occurred())
        return -1;
    return 0;
}

/* Hold the added module through the lookup. The key can be an
   independent Python object, and the lookup may execute callbacks. */
PyObject *client_add_then_get(const char *receiver, PyObject *value)
{
    PyObject *temporary = PyImport_AddModuleRef(receiver);
    if (temporary) {
        PyObject *result = PyImport_GetModule(value);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
