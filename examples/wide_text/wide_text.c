#define Py_LIMITED_API 0x030D0000
/* Resolve Cerberus's symbolic wchar_t to the checked Linux ABI. */
#ifdef __cerb__
#define __cerbty_wchar_t int
#endif
#include <Python.h>
#ifndef __cerb__
_Static_assert(sizeof(wchar_t) == 4 && _Generic((wchar_t)0, int: 1, default: 0),
               "WideText requires 32-bit signed wchar_t");
#endif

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
