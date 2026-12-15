#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_text(const char *, int);
void client_location(const char *, int);
void client_column(const char *, int, int);
PyObject *client_capture(const char *);

PyObject *inspect_text(const char *filename, int line)
{
    PyObject *found = client_text(filename, line);
    /* Observe the pending indicator before invoking any other Python API. */
    PyObject *error = PyErr_GetRaisedException();
    PyObject *pair = PyTuple_Pack(2, found ? found : Py_None, error ? error : Py_None);
    Py_XDECREF(found);
    Py_XDECREF(error);
    return pair;
}

PyObject *inspect_location(PyObject *exc, const char *filename, int line)
{
    Py_IncRef(exc);
    PyErr_SetRaisedException(exc);
    client_location(filename, line);
    return PyErr_GetRaisedException();
}

PyObject *inspect_column(PyObject *exc, const char *filename, int line, int column)
{
    Py_IncRef(exc);
    PyErr_SetRaisedException(exc);
    client_column(filename, line, column);
    return PyErr_GetRaisedException();
}

PyObject *inspect_capture(PyObject *exc, const char *filename)
{
    Py_IncRef(exc);
    PyErr_SetRaisedException(exc);
    return client_capture(filename);
}
