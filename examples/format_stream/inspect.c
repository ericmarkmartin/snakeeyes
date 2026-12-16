#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_capture(const char *, PyObject *);

PyObject *inspect_capture(const char *fmt, PyObject *item, PyObject *saved)
{
    PyErr_SetRaisedException(Py_NewRef(saved));
    return client_capture(fmt, item);
}
