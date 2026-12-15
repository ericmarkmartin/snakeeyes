#define Py_LIMITED_API 0x030D0000
#include <Python.h>

Py_UCS4 *client_ucs4(PyObject *receiver, Py_UCS4 *output, Py_ssize_t size, int copy_null)
{
    return PyUnicode_AsUCS4(receiver, output, size, copy_null);
}

Py_UCS4 *client_ucs4_copy(PyObject *receiver)
{
    return PyUnicode_AsUCS4Copy(receiver);
}

PyObject *client_from_wide(const wchar_t *receiver, Py_ssize_t index)
{
    return PyUnicode_FromWideChar(receiver, index);
}

Py_ssize_t client_wide(PyObject *receiver, wchar_t *output, Py_ssize_t size)
{
    return PyUnicode_AsWideChar(receiver, output, size);
}

wchar_t *client_wide_copy(PyObject *receiver, Py_ssize_t *value)
{
    return PyUnicode_AsWideCharString(receiver, value);
}

Py_UCS4 client_first(PyObject *receiver)
{
    Py_UCS4 *copy = PyUnicode_AsUCS4Copy(receiver);
    if (copy) {
        Py_UCS4 first = *copy;
        PyMem_Free(copy);
        return first;
    }
    return 0xFFFFFFFFU;
}
