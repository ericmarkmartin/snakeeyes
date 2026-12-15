#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_warn(PyObject *category, const char *text, Py_ssize_t level)
{
    return PyErr_WarnEx(category, text, level);
}

int client_explicit(PyObject *category, const char *text, const char *filename,
                    int line, const char *modname, PyObject *registry)
{
    return PyErr_WarnExplicit(category, text, filename, line, modname, registry);
}

PyObject *client_capture(const char *receiver)
{
    PyErr_WarnEx(NULL, receiver, 1L);
    return PyErr_GetRaisedException();
}
