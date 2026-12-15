#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_repr(PyObject *receiver)
{
    return PyObject_Repr(receiver);
}

PyObject *client_str(PyObject *receiver)
{
    return PyObject_Str(receiver);
}

PyObject *client_ascii(PyObject *receiver)
{
    return PyObject_ASCII(receiver);
}

PyObject *client_bytes(PyObject *receiver)
{
    return PyObject_Bytes(receiver);
}

PyObject *client_format(PyObject *receiver, PyObject *value)
{
    return PyObject_Format(receiver, value);
}

PyObject *client_bytes_from(PyObject *receiver)
{
    return PyBytes_FromObject(receiver);
}

PyObject *client_bytearray_from(PyObject *receiver)
{
    return PyByteArray_FromObject(receiver);
}

PyObject *client_bytes_repr(PyObject *receiver, int index)
{
    return PyBytes_Repr(receiver, index);
}
