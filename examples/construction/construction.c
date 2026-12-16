#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_list_new(Py_ssize_t value)
{
    return PyList_New(value);
}

PyObject *client_tuple_new(Py_ssize_t value)
{
    return PyTuple_New(value);
}

int client_list_fill(PyObject *receiver, Py_ssize_t key, PyObject *value)
{
    return PyList_SetItem(receiver, key, value);
}

int client_tuple_fill(PyObject *receiver, Py_ssize_t key, PyObject *value)
{
    return PyTuple_SetItem(receiver, key, value);
}

/* A private one-slot container and index zero guarantee SetItem succeeds. */
PyObject *client_tuple_one(PyObject *receiver)
{
    PyObject *result = PyTuple_New(1L);
    if (result) {
        PyTuple_SetItem(result, 0L, (Py_NewRef)(receiver));
    }
    return result;
}

PyObject *client_list_one(PyObject *receiver)
{
    PyObject *result = PyList_New(1L);
    if (result) {
        PyList_SetItem(result, 0L, (Py_NewRef)(receiver));
    }
    return result;
}

/* Retaining the receiver makes the uniqueness test fail before indexing. */
int client_tuple_self(PyObject *receiver, Py_ssize_t index)
{
    return client_tuple_fill(receiver, index, (Py_NewRef)(receiver));
}

/* A capsule destructor installed by the private builder. The context
   points to a result cell, and the payload borrows the containing tuple
   through the SetItem call. Only the populated slot is inspected. */
void client_tuple_observer(PyObject *receiver)
{
    PyObject **cell = PyCapsule_GetContext(receiver);
    *cell = PyTuple_GetItem(PyCapsule_GetPointer(receiver, NULL), 0L);
}
