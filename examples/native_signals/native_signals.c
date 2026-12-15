#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyOS_sighandler_t client_get(int number)
{
    return PyOS_getsig(number);
}

PyOS_sighandler_t client_set(int number, PyOS_sighandler_t handler)
{
    return PyOS_setsig(number, handler);
}

PyOS_sighandler_t client_set_then_get(int number, PyOS_sighandler_t handler)
{
    PyOS_setsig(number, handler);
    return PyOS_getsig(number);
}
