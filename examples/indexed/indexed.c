#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_list_get(PyObject *receiver, Py_ssize_t index)
{
    return PyList_GetItem(receiver, index);
}

PyObject *client_list_ref(PyObject *receiver, Py_ssize_t index)
{
    return PyList_GetItemRef(receiver, index);
}

PyObject *client_tuple_get(PyObject *receiver, Py_ssize_t index)
{
    return PyTuple_GetItem(receiver, index);
}

/* Keep the caller's reference even if the assignment fails. */
int client_list_set(PyObject *receiver, Py_ssize_t key, PyObject *value)
{
    Py_IncRef(value);
    return PyList_SetItem(receiver, key, value);
}

int client_list_insert(PyObject *receiver, Py_ssize_t key, PyObject *value)
{
    return PyList_Insert(receiver, key, value);
}

PyObject *client_sequence_get(PyObject *receiver, Py_ssize_t index)
{
    return PySequence_GetItem(receiver, index);
}

int client_sequence_set(PyObject *receiver, Py_ssize_t key, PyObject *value)
{
    return PySequence_SetItem(receiver, key, value);
}

int client_sequence_delete(PyObject *receiver, Py_ssize_t index)
{
    return PySequence_DelItem(receiver, index);
}

PyObject *client_tuple_ref(PyObject *receiver, Py_ssize_t index)
{
    return (Py_XNewRef)(PyTuple_GetItem(receiver, index));
}
