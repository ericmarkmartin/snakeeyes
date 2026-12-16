#define Py_LIMITED_API 0x030D0000
#include <Python.h>

double client_float_value(PyObject *receiver)
{
    return PyFloat_AsDouble(receiver);
}

double client_long_value(PyObject *receiver)
{
    return PyLong_AsDouble(receiver);
}

double client_real(PyObject *receiver)
{
    return PyComplex_RealAsDouble(receiver);
}

double client_imag(PyObject *receiver)
{
    return PyComplex_ImagAsDouble(receiver);
}

PyObject *client_float_error(PyObject *receiver)
{
    PyFloat_AsDouble(receiver);
    return PyErr_Occurred();
}

PyObject *client_float_parse(PyObject *receiver)
{
    return PyFloat_FromString(receiver);
}

PyObject *client_float_info(void)
{
    return PyFloat_GetInfo();
}

/* Only nest infallible producers. The two limits are independent. */
PyObject *client_float_max(void)
{
    return PyFloat_FromDouble(PyFloat_GetMax());
}

PyObject *client_long_min(void)
{
    return PyLong_FromDouble(PyFloat_GetMin());
}

PyObject *client_complex_limits(void)
{
    return PyComplex_FromDoubles(PyFloat_GetMin(), PyFloat_GetMax());
}

/* Probe the indicator directly. A successful result can also be -1. */
PyObject *client_imag_retry_error(PyObject *receiver)
{
    PyComplex_ImagAsDouble(receiver);
    if (PyErr_Occurred()) {
        PyErr_Clear();
        PyComplex_ImagAsDouble(receiver);
    }
    return PyErr_Occurred();
}
