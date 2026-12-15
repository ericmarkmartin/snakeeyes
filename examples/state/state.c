#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_get_handled(void)
{
    return PyErr_GetHandledException();
}

void client_set_handled(PyObject *receiver)
{
    PyErr_SetHandledException(receiver);
}

void client_get_info(PyObject **type, PyObject **value, PyObject **trace)
{
    PyErr_GetExcInfo(type, value, trace);
}

void client_set_info(PyObject *type, PyObject *value, PyObject *trace)
{
    PyErr_SetExcInfo(type, value, trace);
}

void client_fetch(PyObject **type, PyObject **value, PyObject **trace)
{
    PyErr_Fetch(type, value, trace);
}

void client_restore(PyObject *type, PyObject *value, PyObject *trace)
{
    PyErr_Restore(type, value, trace);
}

void client_normalize(PyObject **type, PyObject **value, PyObject **trace)
{
    PyErr_NormalizeException(type, value, trace);
}

void client_roundtrip(void)
{
    PyObject *type, *value, *trace;
    PyErr_Fetch(&type, &value, &trace);
    PyErr_Restore(type, value, trace);
}

PyObject *client_change_handled(PyObject *receiver)
{
    PyErr_SetHandledException(receiver);
    return PyErr_GetHandledException();
}
