#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_table(void);
PyObject *client_get(PyObject *);
PyObject *client_add(PyObject *);
PyObject *client_add_bytes(const char *);

PyObject *inspect_table(void)
{
    return Py_XNewRef(client_table());
}

PyObject *inspect_get(PyObject *name, PyObject *absent)
{
    PyObject *result = client_get(name);
    if (result || PyErr_Occurred())
        return result;
    return Py_NewRef(absent);
}

PyObject *inspect_add(PyObject *name)
{
    return Py_XNewRef(client_add(name));
}

PyObject *inspect_add_bytes(const char *name)
{
    return Py_XNewRef(client_add_bytes(name));
}


int client_module_status(PyObject *);

int inspect_module_status(PyObject *name, int *recorded)
{
    int status = client_module_status(name);
    *recorded = status;
    return status;
}

PyObject *client_add_then_get(const char *, PyObject *);

PyObject *inspect_add_then_get(const char *name, PyObject *key, PyObject *absent)
{
    PyObject *result = client_add_then_get(name, key);
    if (result || PyErr_Occurred())
        return result;
    return Py_NewRef(absent);
}
