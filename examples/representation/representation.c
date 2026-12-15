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

/* Preserve embedded NULs and release the temporary Unicode object even
   when encoding fails. */
PyObject *client_ascii_bytes(PyObject *receiver)
{
    PyObject *temporary = PyObject_ASCII(receiver);
    if (temporary) {
        PyObject *result = PyUnicode_AsASCIIString(temporary);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}


/* The first representation can change the receiver's class.
   Keep it alive through the second call, then drop it on either exit. */
PyObject *client_repr_twice(PyObject *receiver)
{
    PyObject *temporary = PyObject_Repr(receiver);
    if (temporary) {
        PyObject *result = PyObject_Repr(receiver);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}
