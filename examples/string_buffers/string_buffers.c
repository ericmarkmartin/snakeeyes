#define Py_LIMITED_API 0x030D0000
#include <Python.h>

char *client_bytes(PyObject *receiver)
{
    return PyBytes_AsString(receiver);
}

int client_bytes_size(PyObject *receiver, char **data, Py_ssize_t *length)
{
    return PyBytes_AsStringAndSize(receiver, data, length);
}

char *client_array(PyObject *receiver)
{
    return PyByteArray_AsString(receiver);
}

const char *client_utf8(PyObject *receiver, Py_ssize_t *length)
{
    return PyUnicode_AsUTF8AndSize(receiver, length);
}

Py_ssize_t client_utf8_size(PyObject *receiver)
{
    Py_ssize_t length;
    PyUnicode_AsUTF8AndSize(receiver, &length);
    return length;
}

unsigned char client_first(PyObject *receiver)
{
    return *(unsigned char *)PyByteArray_AsString(receiver);
}

/* Requires a nonempty bytearray and permission to mutate its contents. */
void client_zero_first(PyObject *receiver)
{
    *PyByteArray_AsString(receiver) = 0;
}
