#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void *client_type_slot(PyTypeObject *receiver, int index)
{
    return PyType_GetSlot(receiver, index);
}

PyObject *client_type_module(PyTypeObject *receiver)
{
    return PyType_GetModule(receiver);
}

PyObject *client_type_module_by_def(PyTypeObject *receiver, PyModuleDef *value)
{
    return PyType_GetModuleByDef(receiver, value);
}

void *client_type_state(PyTypeObject *receiver)
{
    return PyType_GetModuleState(receiver);
}

void *client_type_data(PyObject *receiver, PyTypeObject *value)
{
    return PyObject_GetTypeData(receiver, value);
}

Py_ssize_t client_type_data_size(PyTypeObject *receiver)
{
    return PyType_GetTypeDataSize(receiver);
}

unsigned int client_clear_cache(void)
{
    return PyType_ClearCache();
}

void client_modified(PyTypeObject *receiver)
{
    PyType_Modified(receiver);
}

PyObject *client_type_module_ref(PyTypeObject *receiver)
{
    return (Py_XNewRef)(PyType_GetModule(receiver));
}

unsigned char client_data_initial(PyObject *receiver, PyTypeObject *value)
{
    return *(unsigned char *)PyObject_GetTypeData(receiver, value);
}
