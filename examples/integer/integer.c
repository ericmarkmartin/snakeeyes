#define Py_LIMITED_API 0x030D0000
#include <Python.h>

Py_ssize_t client_as_ssize(PyObject *receiver)
{
    return PyLong_AsSsize_t(receiver);
}

/* Probe convertibility. The borrowed exception type is valid while the
   exception remains installed. The caller owns no new reference. */
PyObject *client_conversion_error(PyObject *receiver)
{
    PyLong_AsSsize_t(receiver);
    return PyErr_Occurred();
}

PyObject *client_clear_and_check(void)
{
    PyErr_Clear();
    return PyErr_Occurred();
}

PyObject *client_discard_conversion(PyObject *receiver)
{
    PyLong_AsSsize_t(receiver);
    return client_clear_and_check();
}

PyObject *client_restore_and_check(void)
{
    PyErr_SetRaisedException(PyErr_GetRaisedException());
    return PyErr_Occurred();
}
