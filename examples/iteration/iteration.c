#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_get_iter(PyObject *receiver)
{
    return PyObject_GetIter(receiver);
}

PyObject *client_get_aiter(PyObject *receiver)
{
    return PyObject_GetAIter(receiver);
}

PyObject *client_self_iter(PyObject *receiver)
{
    return PyObject_SelfIter(receiver);
}

PyObject *client_next(PyObject *receiver)
{
    return PyIter_Next(receiver);
}

/* Advance once, dropping the yielded reference if there is one. */
PyObject *client_skip_error(PyObject *receiver)
{
    Py_DecRef(PyIter_Next(receiver));
    return PyErr_Occurred();
}

PyObject *client_retain(PyObject *receiver)
{
    Py_IncRef(receiver);
    return receiver;
}
