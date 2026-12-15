#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyCodeObject *client_code(PyFrameObject *receiver)
{
    return PyFrame_GetCode(receiver);
}

int client_line(PyFrameObject *receiver)
{
    return PyFrame_GetLineNumber(receiver);
}

int client_here(PyFrameObject *receiver)
{
    return PyTraceBack_Here(receiver);
}

int client_print(PyObject *receiver, PyObject *value)
{
    return PyTraceBack_Print(receiver, value);
}

PyObject *client_capture(PyFrameObject *receiver)
{
    PyTraceBack_Here(receiver);
    return PyErr_GetRaisedException();
}
