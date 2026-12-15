#define Py_LIMITED_API 0x030D0000
#include <Python.h>

/* Direct list storage operations. Hold the selected item across deletion. */
PyObject *client_list_pop(PyObject *receiver, Py_ssize_t index)
{
    if (index < 0) {
        Py_ssize_t count = PyList_Size(receiver);
        if (count < 0) {
            return NULL;
        }
        index = index + count;
    }

    PyObject *item = PyList_GetItemRef(receiver, index);
    if (item) {
        if (PyList_SetSlice(receiver, index, index + 1, NULL)) {
            Py_DecRef(item);
            return NULL;
        }
        return item;
    }
    return NULL;
}


/* Dispatch length on the owned result after the deletion commits.
   Release the temporary even when the length method raises. */
Py_ssize_t client_list_pop_length(PyObject *receiver, Py_ssize_t index)
{
    PyObject *temporary = client_list_pop(receiver, index);
    if (temporary) {
        Py_ssize_t size = PyObject_Size(temporary);
        Py_DecRef(temporary);
        return size;
    }
    return -1;
}


/* A concrete sq_length slot for the error-after-deletion example. */
Py_ssize_t client_reject_length(PyObject *Py_UNUSED(receiver))
{
    PyErr_NoMemory();
    return -1;
}


/* For a list and a valid index, retry one failed deletion. Callers
   relying on the original index need exception cleanup to preserve
   the list. Neither a successful deletion nor a method gets retried. */
PyObject *client_retry_pop(PyObject *receiver, Py_ssize_t index)
{
    PyObject *item = client_list_pop(receiver, index);
    if (item) {
        return item;
    }
    PyErr_Clear();
    return client_list_pop(receiver, index);
}


/* Use the same measuring caller with the retrying operation. */
Py_ssize_t client_retry_length(PyObject *receiver, Py_ssize_t index)
{
    PyObject *temporary = client_retry_pop(receiver, index);
    if (temporary) {
        Py_ssize_t size = PyObject_Size(temporary);
        Py_DecRef(temporary);
        return size;
    }
    return -1;
}
