#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_method(PyTypeObject *receiver, PyMethodDef *value)
{
    return PyDescr_NewMethod(receiver, value);
}

PyObject *client_class(PyTypeObject *receiver, PyMethodDef *value)
{
    return PyDescr_NewClassMethod(receiver, value);
}

PyObject *client_member(PyTypeObject *receiver, PyMemberDef *value)
{
    return PyDescr_NewMember(receiver, value);
}

PyObject *client_getset(PyTypeObject *receiver, PyGetSetDef *value)
{
    return PyDescr_NewGetSet(receiver, value);
}

PyObject *client_wrapper(PyObject *receiver, PyObject *value)
{
    return PyWrapper_New(receiver, value);
}
