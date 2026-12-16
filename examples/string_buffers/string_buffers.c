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

/* A sized bytes object has one extra readable zero byte, even at size zero. */
int client_copy_first(const char *input, Py_ssize_t length)
{
    PyObject *copy = PyBytes_FromStringAndSize(input, length);
    if (copy) {
        char *data;
        Py_ssize_t size;
        if (PyBytes_AsStringAndSize(copy, &data, &size)) {
            Py_DecRef(copy);
            return -1;
        }
        int result = *(unsigned char *)data;
        Py_DecRef(copy);
        return result;
    }
    return -1;
}

/* Read the first unsigned byte, or the empty array's terminator.
   A positive length requires a readable input buffer. */
int client_array_first(const char *input, Py_ssize_t length)
{
    PyObject *copy = PyByteArray_FromStringAndSize(input, length);
    if (copy) {
        int result = client_first(copy);
        Py_DecRef(copy);
        return result;
    }
    return -1;
}

/* Return an independent copy with the first byte cleared, if any. */
PyObject *client_array_zero(const char *input, Py_ssize_t length)
{
    PyObject *copy = PyByteArray_FromStringAndSize(input, length);
    if (copy) {
        if (length) {
            client_zero_first(copy);
        }
    }
    return copy;
}
