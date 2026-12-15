#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_capsule(void *receiver, const char *key, PyCapsule_Destructor value)
{
    return PyCapsule_New(receiver, key, value);
}

int client_capsule_valid(PyObject *receiver, const char *value)
{
    return PyCapsule_IsValid(receiver, value);
}

void *client_pointer(PyObject *receiver, const char *value)
{
    return PyCapsule_GetPointer(receiver, value);
}

void *client_find(PyObject *receiver, const char *value)
{
    if (PyCapsule_IsValid(receiver, value) == 1) {
        return PyCapsule_GetPointer(receiver, value);
    }
    return NULL;
}

const char *client_name(PyObject *receiver)
{
    return PyCapsule_GetName(receiver);
}

PyCapsule_Destructor client_destructor(PyObject *receiver)
{
    return PyCapsule_GetDestructor(receiver);
}

void *client_context(PyObject *receiver)
{
    return PyCapsule_GetContext(receiver);
}

int client_set_pointer(PyObject *receiver, void *value)
{
    return PyCapsule_SetPointer(receiver, value);
}

int client_set_name(PyObject *receiver, const char *value)
{
    return PyCapsule_SetName(receiver, value);
}

int client_set_destructor(PyObject *receiver, PyCapsule_Destructor value)
{
    return PyCapsule_SetDestructor(receiver, value);
}

int client_set_context(PyObject *receiver, void *value)
{
    return PyCapsule_SetContext(receiver, value);
}

void *client_capsule_import(const char *receiver, int index)
{
    return PyCapsule_Import(receiver, index);
}
