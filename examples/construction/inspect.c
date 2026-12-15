#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_list_new(Py_ssize_t);
PyObject *client_tuple_new(Py_ssize_t);
int client_list_fill(PyObject *, Py_ssize_t, PyObject *);
int client_tuple_fill(PyObject *, Py_ssize_t, PyObject *);

/* Never pass a partially initialized container across the Python boundary.
   Exercise replacement as well as initialization in reverse index order. */
PyObject *inspect_build(int tuple, PyObject *first, PyObject *second, Py_ssize_t index)
{
    if (index == 1) {
        PyErr_BadArgument();
        return NULL;
    }
    PyObject *obj = tuple ? client_tuple_new(2) : client_list_new(2);
    int (*fill)(PyObject *, Py_ssize_t, PyObject *) =
        tuple ? client_tuple_fill : client_list_fill;
    if (!obj) {
        return NULL;
    }
    if (fill(obj, 1, Py_NewRef(first)) < 0 ||
        fill(obj, index, Py_NewRef(first)) < 0 ||
        fill(obj, 1, Py_NewRef(second)) < 0) {
        Py_DecRef(obj);
        return NULL;
    }
    return obj;
}

int inspect_shared(PyObject *obj, PyObject *value)
{
    return client_tuple_fill(obj, 0, Py_NewRef(value));
}
