#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_generic_get(PyObject *receiver, PyObject *value)
{
    return PyObject_GenericGetAttr(receiver, value);
}

int client_generic_set(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyObject_GenericSetAttr(receiver, key, value);
}

PyObject *client_get_dict(PyObject *receiver, void *value)
{
    return PyObject_GenericGetDict(receiver, value);
}

int client_set_dict(PyObject *receiver, PyObject *key, void *value)
{
    return PyObject_GenericSetDict(receiver, key, value);
}

/* The write may invoke a setter. Only read back after a successful write. */
PyObject *client_set_get(PyObject *receiver, PyObject *key, PyObject *value)
{
    if (PyObject_GenericSetAttr(receiver, key, value) == 0) {
        return PyObject_GenericGetAttr(receiver, key);
    }
    return NULL;
}
