#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_from_spec(PyType_Spec *receiver)
{
    return PyType_FromSpec(receiver);
}

PyObject *client_with_bases(PyType_Spec *receiver, PyObject *value)
{
    return PyType_FromSpecWithBases(receiver, value);
}

PyObject *client_from_module(PyObject *receiver, PyType_Spec *key, PyObject *value)
{
    return PyType_FromModuleAndSpec(receiver, key, value);
}

PyObject *client_from_metaclass(PyTypeObject *meta, PyObject *module,
                                PyType_Spec *spec, PyObject *bases)
{
    return PyType_FromMetaclass(meta, module, spec, bases);
}

int client_ready(PyTypeObject *receiver)
{
    return PyType_Ready(receiver);
}
