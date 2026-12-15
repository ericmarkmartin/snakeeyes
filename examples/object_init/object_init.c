#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_generic_alloc(PyTypeObject *receiver, Py_ssize_t index)
{
    return PyType_GenericAlloc(receiver, index);
}

PyObject *client_generic_new(PyTypeObject *receiver, PyObject *key, PyObject *value)
{
    return PyType_GenericNew(receiver, key, value);
}

PyObject *client_init(PyObject *receiver, PyTypeObject *value)
{
    return PyObject_Init(receiver, value);
}

PyVarObject *client_init_var(PyVarObject *receiver, PyTypeObject *key, Py_ssize_t value)
{
    return PyObject_InitVar(receiver, key, value);
}

/* For a plain heap type whose instances contain just a PyObject. */
PyObject *client_allocate_fixed(PyTypeObject *receiver)
{
    return PyObject_Init(PyObject_Malloc(sizeof(PyObject)), receiver);
}
