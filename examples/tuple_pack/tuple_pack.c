#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyTuple_Pack()
// snakeeyes-variadic PyTuple_Pack(PyObject *)
// snakeeyes-variadic PyTuple_Pack(PyObject *, PyObject *)

PyObject *client_empty(void)
{
    return PyTuple_Pack(0);
}

PyObject *client_single(PyObject *receiver)
{
    return PyTuple_Pack(1, receiver);
}

PyObject *client_pair(PyObject *receiver, PyObject *value)
{
    return PyTuple_Pack(2, receiver, value);
}

PyObject *client_repeat(PyObject *receiver)
{
    return PyTuple_Pack(2, receiver, receiver);
}

PyObject *client_project(PyObject *receiver, Py_ssize_t index)
{
    PyObject *temporary = client_repeat(receiver);
    if (temporary) {
        PyObject *result = (Py_XNewRef)(PyTuple_GetItem(temporary, index));
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
