#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_init(PyModuleDef *receiver)
{
    return PyModuleDef_Init(receiver);
}

PyObject *client_repeat(PyModuleDef *receiver)
{
    PyModuleDef_Init(receiver);
    return PyModuleDef_Init(receiver);
}

Py_ssize_t client_index(PyModuleDef *receiver)
{
    PyModuleDef_Init(receiver);
    return receiver->m_base.m_index;
}
