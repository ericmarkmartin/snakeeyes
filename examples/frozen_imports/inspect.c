#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_load(PyObject *);

PyObject *inspect_load(PyObject *name, PyObject *absent)
{
    PyObject *result = client_load(name);
    if (result || PyErr_Occurred())
        return result;
    return Py_NewRef(absent);
}
