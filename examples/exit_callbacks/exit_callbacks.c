#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_register(void (*receiver)(void))
{
    return Py_AtExit(receiver);
}

void client_noop(void)
{
}

/* A short registration leaves the earlier successes installed. */
int client_pair(void (*first)(void), void (*second)(void))
{
    if (Py_AtExit(first)) {
        return 0;
    }
    if (Py_AtExit(second)) {
        return 1;
    }
    return 2;
}
