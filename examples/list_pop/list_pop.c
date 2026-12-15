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
