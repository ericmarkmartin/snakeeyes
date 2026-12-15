#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_here(PyFrameObject *);
PyObject *client_capture(PyFrameObject *);

PyObject *inspect_here(PyObject *error, PyFrameObject *frame)
{
    Py_IncRef(error);
    PyErr_SetRaisedException(error);
    if (client_here(frame) < 0)
        return NULL;
    return PyErr_GetRaisedException();
}

PyObject *inspect_capture(PyObject *error, PyFrameObject *frame)
{
    Py_IncRef(error);
    PyErr_SetRaisedException(error);
    return client_capture(frame);
}
