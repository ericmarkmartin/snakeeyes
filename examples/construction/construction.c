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

/* receiver is a private tuple with one empty slot. The cell stays
   valid until replacement synchronously releases the old capsule. */
int client_observed_fill(PyObject *receiver, PyObject *value, void *cell)
{
    PyObject *capsule = PyCapsule_New(receiver, NULL, NULL);
    if (capsule) {
        if (PyCapsule_SetContext(capsule, cell) < 0) {
            Py_DecRef(capsule);
            return -1;
        }
        if (client_tuple_fill(receiver, 0L, capsule) < 0) {
            return -1;
        }
        /* The private slot now owns the only reference to capsule. */
        if (PyCapsule_SetDestructor(capsule, client_tuple_observer) < 0) {
            return -1;
        }
        return client_tuple_fill(receiver, 0L, (Py_NewRef)(value));
    }
    return -1;
}

/* The returned tuple owns the value observed through the output cell.
   A failed capsule allocation leaves the tuple's slot empty. */
PyObject *client_tuple_witness(PyObject *value, void *cell)
{
    PyObject *result = client_tuple_new(1L);
    if (result) {
        if (client_observed_fill(result, value, cell) < 0) {
            Py_DecRef(result);
            return NULL;
        }
    }
    return result;
}

/* Cancel an unpublished builder. NULL slots have no references to release. */
int client_tuple_cancel(Py_ssize_t value)
{
    PyObject *result = client_tuple_new(value);
    if (result) {
        Py_DecRef(result);
        return 0;
    }
    return -1;
}

/* saved starts empty. On a failure, take the pending exception into
   that slot and retry with the same input. The caller owns the saved
   exception even if the second call also fails. */
PyObject *client_tuple_retry(PyObject *value, void *cell, PyObject **saved)
{
    PyObject *result = client_tuple_witness(value, cell);
    if (result) {
        return result;
    }
    *saved = PyErr_GetRaisedException();
    return client_tuple_witness(value, cell);
}
