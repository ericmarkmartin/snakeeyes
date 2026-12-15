#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_get(const char *receiver)
{
    return PySys_GetObject(receiver);
}

int client_set(const char *receiver, PyObject *value)
{
    return PySys_SetObject(receiver, value);
}

PyObject *client_hold(const char *receiver)
{
    return (Py_XNewRef)(PySys_GetObject(receiver));
}

PyObject *client_xoptions(void)
{
    return PySys_GetXOptions();
}

PyObject *client_hold_options(void)
{
    return (Py_XNewRef)(PySys_GetXOptions());
}

#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
void client_reset(void)
{
    PySys_ResetWarnOptions();
}
#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif
