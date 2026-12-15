#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_display(PyObject *unused, PyObject *value, PyObject *trace)
{
    PyErr_Display(unused, value, trace);
}

void client_exception(PyObject *receiver)
{
    PyErr_DisplayException(receiver);
}

void client_unraisable(PyObject *receiver)
{
    PyErr_WriteUnraisable(receiver);
}

void client_print(void)
{
    PyErr_Print();
}

void client_print_ex(int value)
{
    PyErr_PrintEx(value);
}

PyObject *client_confirm(PyObject *receiver)
{
    PyErr_WriteUnraisable(receiver);
    return PyErr_GetRaisedException();
}
