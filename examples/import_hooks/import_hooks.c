#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_import(PyObject *receiver)
{
    return PyImport_Import(receiver);
}

PyObject *client_import_bytes(const char *receiver)
{
    return PyImport_ImportModule(receiver);
}

/* Deprecated at compile time and at call time in 3.13. */
#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
PyObject *client_no_block(const char *receiver)
{
    return PyImport_ImportModuleNoBlock(receiver);
}

#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif

PyObject *client_reload(PyObject *receiver)
{
    return PyImport_ReloadModule(receiver);
}

PyObject *client_import_reload(PyObject *receiver)
{
    PyObject *temporary = PyImport_Import(receiver);
    if (temporary) {
        PyObject *result = PyImport_ReloadModule(temporary);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
