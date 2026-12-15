#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_seq_iter(PyObject *receiver)
{
    return PySeqIter_New(receiver);
}

PyObject *client_call_iter(PyObject *receiver, PyObject *value)
{
    return PyCallIter_New(receiver, value);
}

PySendResult client_send(PyObject *receiver, PyObject *key, PyObject **value)
{
    return PyIter_Send(receiver, key, value);
}

/* Keep a final result. Drop a yielded item and propagate any error. */
PyObject *client_take_return(PyObject *receiver, PyObject *value)
{
    PyObject *item;
    if (PyIter_Send(receiver, value, &item) == PYGEN_RETURN) {
        return item;
    }
    Py_DecRef(item);
    return NULL;
}
