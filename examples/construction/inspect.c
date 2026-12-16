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

void client_tuple_observer(PyObject *);

/* Dropping the only reference to the capsule invokes the generated
   observer. Neither capsule field increments the tuple's reference count.
   The observer's context is valid for the entire synchronous replacement. */
PyObject *inspect_tuple_replace(PyObject *value, PyObject **seen)
{
    *seen = NULL;
    PyObject *obj = client_tuple_new(1);
    if (!obj) {
        return NULL;
    }
    PyObject *capsule = PyCapsule_New(obj, NULL, NULL);
    if (!capsule) {
        Py_DecRef(obj);
        return NULL;
    }
    if (PyCapsule_SetContext(capsule, seen) < 0) {
        Py_DecRef(capsule);
        Py_DecRef(obj);
        return NULL;
    }
    if (client_tuple_fill(obj, 0, capsule) < 0) {
        Py_DecRef(obj);
        return NULL;
    }
    /* The slot now owns capsule. Arm the destructor only once the
       builder holds a complete tuple and the context is installed. */
    if (PyCapsule_SetDestructor(capsule, client_tuple_observer) < 0) {
        Py_DecRef(obj);
        return NULL;
    }
    /* The public constructor leaves this capsule off the GC list.
       Exercise the idle path in PyObject_GC_UnTrack. */
    if (PyObject_GC_IsTracked(capsule)) {
        PyCapsule_SetDestructor(capsule, NULL);
        Py_DecRef(obj);
        PyErr_SetString(PyExc_AssertionError, "fresh capsule is tracked");
        return NULL;
    }
    if (client_tuple_fill(obj, 0, Py_NewRef(value)) < 0) {
        PyCapsule_SetDestructor(capsule, NULL);
        Py_DecRef(obj);
        return NULL;
    }
    return obj;
}

int client_observed_fill(PyObject *, PyObject *, void *);

PyObject *inspect_tuple_setup(PyObject *value, PyObject **seen)
{
    *seen = NULL;
    PyObject *obj = client_tuple_new(1);
    if (!obj) {
        return NULL;
    }
    if (client_observed_fill(obj, value, seen) < 0) {
        Py_DecRef(obj);
        return NULL;
    }
    return obj;
}
