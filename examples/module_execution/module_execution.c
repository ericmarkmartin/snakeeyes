#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_exec(PyObject *receiver, PyModuleDef *value)
{
    return PyModule_ExecDef(receiver, value);
}

PyObject *client_error(PyObject *receiver, PyModuleDef *value)
{
    PyModule_ExecDef(receiver, value);
    return PyErr_GetRaisedException();
}

PyObject *client_load(PyModuleDef *receiver, PyObject *value)
{
    PyObject *module = PyModule_FromDefAndSpec2(receiver, value, PYTHON_ABI_VERSION);
    if (module) {
        if (PyModule_ExecDef(module, receiver))
            Py_DecRef(module);
        else
            return module;
    }
    return NULL;
}
