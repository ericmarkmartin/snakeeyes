#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_gather(void *target, const Py_buffer *source, Py_ssize_t count, char order)
{
    return PyBuffer_ToContiguous(target, source, count, order);
}

int client_scatter(const Py_buffer *target, const void *source, Py_ssize_t count, char order)
{
    return PyBuffer_FromContiguous(target, source, count, order);
}

int client_copy(PyObject *receiver, PyObject *value)
{
    return PyObject_CopyData(receiver, value);
}

/* The frontend needs the ASCII integer spelling, checked in inspect.c. */
#define ORDER_C 67

int client_roundtrip(const Py_buffer *receiver, void *value, Py_ssize_t count)
{
    if (PyBuffer_ToContiguous(value, receiver, count, ORDER_C))
        return -1;
    return PyBuffer_FromContiguous(receiver, value, count, ORDER_C);
}
