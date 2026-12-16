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

PyObject *client_top_bytes(const char *receiver)
{
    return PyImport_ImportModuleLevel(receiver, NULL, NULL, NULL, 0);
}

/* Keep the pending exception for the caller on failure. Py_DecRef
   also accepts NULL, so both exits take the same cleanup path. */
PyObject *client_import_indicator(const char *receiver)
{
    Py_DecRef(client_top_bytes(receiver));
    return PyErr_Occurred();
}

/* The first result is used only for its effects. A finalizer can
   install the very object that the next import will find. */
PyObject *client_repeat_import(const char *receiver)
{
    if (client_import_indicator(receiver)) {
        return NULL;
    }
    return client_top_bytes(receiver);
}
