#define Py_LIMITED_API 0x030D0000
#include <Python.h>

_Static_assert(sizeof(double) == 8 && _Alignof(double) == 8, "unexpected double layout");
double client_float_value(PyObject *receiver);

/* Inspect both results before ctypes turns the exception into a Python raise. */
int inspect_minus_one(PyObject *receiver)
{
    double value = client_float_value(receiver);
    int raised = PyErr_Occurred() != NULL;
    PyErr_Clear();
    return value == -1.0 ? raised : -1;
}
