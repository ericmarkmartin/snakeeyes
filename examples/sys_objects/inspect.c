#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_hold(const char *);

PyObject *inspect_pending(const char *key, PyObject *error)
{
    PyErr_SetRaisedException(Py_NewRef(error));
    PyObject *obj = client_hold(key);
    Py_XDECREF(obj);
    return PyErr_GetRaisedException();
}
