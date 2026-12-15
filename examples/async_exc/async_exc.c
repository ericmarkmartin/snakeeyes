#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_set(unsigned long target, PyObject *error)
{
    return PyThreadState_SetAsyncExc(target, error);
}

int client_cancel(unsigned long value)
{
    return PyThreadState_SetAsyncExc(value, NULL);
}

/* The runtime can run cleanup while displacing an older queued
   exception, so the second lookup may see a different registry. */
int client_replace_and_cancel(unsigned long target, PyObject *error)
{
    PyThreadState_SetAsyncExc(target, error);
    return PyThreadState_SetAsyncExc(target, NULL);
}
