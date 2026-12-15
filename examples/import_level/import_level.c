#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_objects(PyObject *name, PyObject *globals, PyObject *locals,
                         PyObject *fromlist, int level)
{
    return PyImport_ImportModuleLevelObject(name, globals, locals, fromlist, level);
}

PyObject *client_bytes(const char *name, PyObject *globals, PyObject *locals,
                       PyObject *fromlist, int level)
{
    return PyImport_ImportModuleLevel(name, globals, locals, fromlist, level);
}

PyObject *client_top(PyObject *receiver)
{
    return PyImport_ImportModuleLevelObject(receiver, NULL, NULL, NULL, 0);
}
