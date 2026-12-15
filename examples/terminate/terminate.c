#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_exit(int status)
{
    Py_Exit(status);
}

void client_fatal(const char *message)
{
    Py_FatalError(message);
}
