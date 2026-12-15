#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_tuple(const char *, PyObject *);

PyObject *inspect_pending(const char *event, PyObject *args, PyObject *saved, int *status)
{
    PyErr_SetRaisedException(Py_NewRef(saved));
    *status = client_tuple(event, args);
    return PyErr_GetRaisedException();
}
