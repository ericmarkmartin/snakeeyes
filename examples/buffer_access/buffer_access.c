#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_acquire(PyObject *receiver, Py_buffer *value, int flags)
{
    return PyObject_GetBuffer(receiver, value, flags);
}

void client_release(Py_buffer *receiver)
{
    PyBuffer_Release(receiver);
}

int client_fill(Py_buffer *view, PyObject *owner, void *data,
                Py_ssize_t count, int readonly, int flags)
{
    return PyBuffer_FillInfo(view, owner, data, count, readonly, flags);
}

/* The release hook can run arbitrary Python, including code that changes
   the exporter. Keep the size observed during the export. */
Py_ssize_t client_size(PyObject *receiver, Py_buffer *value)
{
    if (PyObject_GetBuffer(receiver, value, PyBUF_SIMPLE))
        return -1;
    Py_ssize_t result = value->len;
    PyBuffer_Release(value);
    return result;
}

Py_ssize_t client_stack_size(PyObject *receiver)
{
    Py_buffer view;
    return client_size(receiver, &view);
}
