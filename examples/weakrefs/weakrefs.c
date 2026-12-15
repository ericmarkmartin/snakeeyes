#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_weakref(PyObject *receiver, PyObject *value)
{
    return PyWeakref_NewRef(receiver, value);
}

PyObject *client_proxy(PyObject *receiver, PyObject *value)
{
    return PyWeakref_NewProxy(receiver, value);
}

PyObject *client_borrow(PyObject *receiver)
{
    return PyWeakref_GetObject(receiver);
}

int client_get_ref(PyObject *receiver, PyObject **value)
{
    return PyWeakref_GetRef(receiver, value);
}

/* Avoid reading the output slot on error. */
PyObject *client_lock(PyObject *receiver)
{
    PyObject *result;
    if (PyWeakref_GetRef(receiver, &result) == 1) {
        return result;
    }
    return NULL;
}

/* Only for use from tp_dealloc. */
void client_clear_weakrefs(PyObject *receiver)
{
    PyObject_ClearWeakRefs(receiver);
}


static PyObject *client_unobserved(PyObject *receiver)
{
    return PyWeakref_NewRef(receiver, NULL);
}

/* Close the weak handle on either exit. A successful lock owns a
   separate strong reference to the original receiver. */
PyObject *client_weak_roundtrip(PyObject *receiver)
{
    PyObject *temporary = client_unobserved(receiver);
    if (temporary) {
        PyObject *result = client_lock(temporary);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
