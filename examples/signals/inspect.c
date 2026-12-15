#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_request(int signum);
int client_check(void);

/* Keep the evaluator from handling pending flags between C calls. */
int inspect_queue(int first, int second)
{
    if (client_request(second) || client_request(first) || client_request(second))
        return -2;
    return client_check();
}

int inspect_rejected(void)
{
    PyErr_SetNone(PyExc_ValueError);
    int ok = client_request(0) == -1 && PyErr_Occurred() == PyExc_ValueError;
    PyErr_Clear();
    return ok;
}
