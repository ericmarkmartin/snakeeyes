#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_get_limit(void)
{
    return Py_GetRecursionLimit();
}

void client_set_limit(int limit)
{
    Py_SetRecursionLimit(limit);
}

int client_enter(const char *receiver)
{
    return Py_EnterRecursiveCall(receiver);
}

void client_leave(void)
{
    Py_LeaveRecursiveCall();
}

int client_repr_enter(PyObject *receiver)
{
    return Py_ReprEnter(receiver);
}

void client_repr_leave(PyObject *receiver)
{
    Py_ReprLeave(receiver);
}

/* Pass the original status back to the caller. Leave only on success. */
int client_call_guard(const char *receiver)
{
    if (Py_EnterRecursiveCall(receiver)) {
        return 1;
    }
    Py_LeaveRecursiveCall();
    return 0;
}

int client_repr_guard(PyObject *receiver)
{
    int status = Py_ReprEnter(receiver);
    if (status) {
        return status;
    }
    Py_ReprLeave(receiver);
    return 0;
}
