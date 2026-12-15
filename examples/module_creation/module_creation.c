#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_create(PyModuleDef *receiver, int version)
{
    return PyModule_Create2(receiver, version);
}

PyObject *client_create_stable(PyModuleDef *receiver)
{
    return PyModule_Create2(receiver, PYTHON_ABI_VERSION);
}

PyObject *client_from_spec(PyModuleDef *definition, PyObject *spec, int version)
{
    return PyModule_FromDefAndSpec2(definition, spec, version);
}

PyObject *client_from_spec_stable(PyModuleDef *receiver, PyObject *value)
{
    return PyModule_FromDefAndSpec2(receiver, value, PYTHON_ABI_VERSION);
}
