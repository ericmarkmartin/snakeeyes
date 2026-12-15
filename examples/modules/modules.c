#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_new_module(const char *receiver)
{
    return PyModule_New(receiver);
}

PyObject *client_new_named(PyObject *receiver)
{
    return PyModule_NewObject(receiver);
}

PyObject *client_module_dict(PyObject *receiver)
{
    return PyModule_GetDict(receiver);
}

PyObject *client_module_name(PyObject *receiver)
{
    return PyModule_GetNameObject(receiver);
}

PyObject *client_module_file(PyObject *receiver)
{
    return PyModule_GetFilenameObject(receiver);
}

const char *client_name_bytes(PyObject *receiver)
{
    return PyModule_GetName(receiver);
}

const char *client_file_bytes(PyObject *receiver)
{
    return PyModule_GetFilename(receiver);
}

PyModuleDef *client_module_def(PyObject *receiver)
{
    return PyModule_GetDef(receiver);
}

void *client_module_state(PyObject *receiver)
{
    return PyModule_GetState(receiver);
}

int client_set_doc(PyObject *receiver, const char *value)
{
    return PyModule_SetDocString(receiver, value);
}

int client_add_type(PyObject *receiver, PyTypeObject *value)
{
    return PyModule_AddType(receiver, value);
}

int client_add(PyObject *receiver, const char *key, PyObject *value)
{
    return PyModule_Add(receiver, key, value);
}

int client_add_object(PyObject *receiver, const char *key, PyObject *value)
{
    return PyModule_AddObject(receiver, key, value);
}

int client_add_ref(PyObject *receiver, const char *key, PyObject *value)
{
    return PyModule_AddObjectRef(receiver, key, value);
}

int client_add_int(PyObject *receiver, const char *key, long value)
{
    return PyModule_AddIntConstant(receiver, key, value);
}

int client_add_string(PyObject *receiver, const char *key, const char *value)
{
    return PyModule_AddStringConstant(receiver, key, value);
}

/* Adapt the legacy steal-on-success rule to unconditional consumption. */
int client_add_owned(PyObject *receiver, const char *key, PyObject *value)
{
    if (PyModule_AddObject(receiver, key, value) == 0) {
        return 0;
    }
    Py_DecRef(value);
    return -1;
}
