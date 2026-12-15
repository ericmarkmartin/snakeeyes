#define Py_LIMITED_API 0x030D0000
#include <Python.h>

// snakeeyes-variadic Py_BuildValue(builder, void *)

PyObject *client_convert(const char *fmt, PyObject *(*make)(void *), void *arg)
{
    return Py_BuildValue(fmt, make, arg);
}

PyObject *client_copy(const char *fmt, va_list values)
{
    return Py_VaBuildValue(fmt, values);
}

PyObject *client_retain(void *receiver)
{
    return (Py_NewRef)(receiver);
}

PyObject *client_with_retain(const char *receiver, void *value)
{
    return client_convert(receiver, client_retain, value);
}
