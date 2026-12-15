#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_from_object(PyObject *receiver)
{
    return PyMemoryView_FromObject(receiver);
}

PyObject *client_from_memory(char *data, Py_ssize_t length, int mode)
{
    return PyMemoryView_FromMemory(data, length, mode);
}

PyObject *client_from_buffer(const Py_buffer *receiver)
{
    return PyMemoryView_FromBuffer(receiver);
}

PyObject *client_contiguous(PyObject *receiver, int mode, char order)
{
    return PyMemoryView_GetContiguous(receiver, mode, order);
}

/* The second view shares the first one's managed buffer. */
PyObject *client_shared(PyObject *receiver)
{
    PyObject *temporary = PyMemoryView_FromObject(receiver);
    if (temporary) {
        PyObject *result = PyMemoryView_FromObject(temporary);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
