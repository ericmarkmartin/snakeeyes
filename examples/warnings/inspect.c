#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_capture(const char *text);

PyObject *inspect_capture(const char *text)
{
    PyObject *error = client_capture(text);
    if (error || PyErr_Occurred())
        return error;
    Py_RETURN_NONE;
}
