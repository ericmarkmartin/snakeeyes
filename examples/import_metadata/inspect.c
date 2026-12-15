#define Py_LIMITED_API 0x030D0000
#include <Python.h>

long client_number(void);

/* Capture both outputs before ctypes converts a pending error. */
long inspect_number(int *raised)
{
    long n = client_number();
    *raised = PyErr_Occurred() != NULL;
    PyErr_Clear();
    return n;
}
