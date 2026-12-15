#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_append(PyObject **receiver, PyObject *value)
{
    PyUnicode_Append(receiver, value);
}

void client_append_del(PyObject **receiver, PyObject *value)
{
    PyUnicode_AppendAndDel(receiver, value);
}

void client_concat(PyObject **receiver, PyObject *value)
{
    PyBytes_Concat(receiver, value);
}

void client_concat_del(PyObject **receiver, PyObject *value)
{
    PyBytes_ConcatAndDel(receiver, value);
}

void client_append_copy(PyObject **receiver, PyObject *value)
{
    PyUnicode_AppendAndDel(receiver, (Py_NewRef)(value));
}

void client_intern(PyObject **receiver)
{
    PyUnicode_InternInPlace(receiver);
}

int client_resize(PyObject **receiver, Py_ssize_t index)
{
    return PyUnicode_Resize(receiver, index);
}

int client_write(PyObject *receiver, Py_ssize_t index, Py_UCS4 ch)
{
    return PyUnicode_WriteChar(receiver, index, ch);
}

PyObject *client_array_concat(PyObject *receiver, PyObject *value)
{
    return PyByteArray_Concat(receiver, value);
}

int client_array_resize(PyObject *receiver, Py_ssize_t index)
{
    return PyByteArray_Resize(receiver, index);
}
