#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_path(PyObject *receiver)
{
    return PyOS_FSPath(receiver);
}

int client_converter(PyObject *receiver, void *value)
{
    return PyUnicode_FSConverter(receiver, value);
}

int client_decoder(PyObject *receiver, void *value)
{
    return PyUnicode_FSDecoder(receiver, value);
}

int client_check_path(PyObject *receiver)
{
    PyObject *path;
    if (PyUnicode_FSConverter(receiver, &path))
        return PyUnicode_FSConverter(NULL, &path);
    return 0;
}

PyObject *client_decode_path(PyObject *receiver)
{
    PyObject *path;
    if (PyUnicode_FSDecoder(receiver, &path))
        return path;
    return NULL;
}
