#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_dict_get(PyObject *receiver, PyObject *value)
{
    return PyDict_GetItem(receiver, value);
}

PyObject *client_dict_checked(PyObject *receiver, PyObject *value)
{
    return PyDict_GetItemWithError(receiver, value);
}

int client_dict_ref(PyObject *receiver, PyObject *key, PyObject **value)
{
    return PyDict_GetItemRef(receiver, key, value);
}

/* Use the exported ABI functions even where Python.h supplies macros. */
PyObject *client_new_ref(PyObject *receiver)
{
    return (Py_NewRef)(receiver);
}

/* Acquire a strong reference before anything can invalidate the borrow.
   The null case preserves the distinction between a miss and an error. */
PyObject *client_dict_promote(PyObject *receiver, PyObject *value)
{
    return (Py_XNewRef)(PyDict_GetItemWithError(receiver, value));
}

/* Retain the original result across a second, potentially reentrant
   search. If the deletion fails, release the temporary under the error. */
PyObject *client_dict_take(PyObject *receiver, PyObject *key)
{
    PyObject *item;
    if (PyDict_GetItemRef(receiver, key, &item) == 1) {
        if (PyDict_DelItem(receiver, key)) {
            Py_DecRef(item);
            return NULL;
        }
        return item;
    }
    return NULL;
}
