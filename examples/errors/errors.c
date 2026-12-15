#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_set_none(PyObject *receiver)
{
    PyErr_SetNone(receiver);
}

void client_set_object(PyObject *receiver, PyObject *value)
{
    PyErr_SetObject(receiver, value);
}

void client_set_string(PyObject *receiver, const char *value)
{
    PyErr_SetString(receiver, value);
}

int client_bad_argument(void)
{
    return PyErr_BadArgument();
}

PyObject *client_no_memory(void)
{
    return PyErr_NoMemory();
}

void client_bad_internal(void)
{
    /* Release-build ABI entry point. The macro injects a file literal. */
    (PyErr_BadInternalCall)();
}

int client_matches(PyObject *receiver)
{
    return PyErr_ExceptionMatches(receiver);
}

int client_given_matches(PyObject *receiver, PyObject *value)
{
    return PyErr_GivenExceptionMatches(receiver, value);
}

int client_set_matches(PyObject *receiver, PyObject *value)
{
    PyErr_SetNone(receiver);
    return PyErr_ExceptionMatches(value);
}

/* Capture the normalized exception, including a failure in user code. */
PyObject *client_capture_object(PyObject *receiver, PyObject *value)
{
    PyErr_SetObject(receiver, value);
    return PyErr_GetRaisedException();
}
