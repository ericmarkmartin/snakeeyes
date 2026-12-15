#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyTypeObject *client_type(PyStructSequence_Desc *receiver)
{
    return PyStructSequence_NewType(receiver);
}

PyObject *client_new(PyTypeObject *receiver)
{
    return PyStructSequence_New(receiver);
}

PyObject *client_get(PyObject *receiver, Py_ssize_t index)
{
    return PyStructSequence_GetItem(receiver, index);
}

void client_fill(PyObject *receiver, Py_ssize_t key, PyObject *value)
{
    PyStructSequence_SetItem(receiver, key, value);
}

PyObject *client_field_ref(PyObject *receiver, Py_ssize_t index)
{
    return (Py_XNewRef)(PyStructSequence_GetItem(receiver, index));
}

/* Transfer a reference into a vacant slot and borrow it back. */
PyObject *client_install(PyObject *receiver, Py_ssize_t key, PyObject *value)
{
    PyStructSequence_SetItem(receiver, key, value);
    return PyStructSequence_GetItem(receiver, key);
}
