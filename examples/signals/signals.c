#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_interrupt(void)
{
    PyErr_SetInterrupt();
}

int client_request(int signum)
{
    return PyErr_SetInterruptEx(signum);
}

int client_occurred(void)
{
    return PyOS_InterruptOccurred();
}

int client_check(void)
{
    return PyErr_CheckSignals();
}

int client_consume(void)
{
    PyErr_SetInterrupt();
    return PyOS_InterruptOccurred();
}

int client_deliver(void)
{
    PyErr_SetInterrupt();
    return PyErr_CheckSignals();
}
