#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_utf7(const char *data, Py_ssize_t size, const char *errors,
                      Py_ssize_t *consumed)
{
    return PyUnicode_DecodeUTF7Stateful(data, size, errors, consumed);
}

PyObject *client_utf8(const char *data, Py_ssize_t size, const char *errors,
                      Py_ssize_t *consumed)
{
    return PyUnicode_DecodeUTF8Stateful(data, size, errors, consumed);
}

PyObject *client_utf16(const char *data, Py_ssize_t size, const char *errors,
                       int *order, Py_ssize_t *consumed)
{
    return PyUnicode_DecodeUTF16Stateful(data, size, errors, order, consumed);
}

PyObject *client_utf32(const char *data, Py_ssize_t size, const char *errors,
                       int *order, Py_ssize_t *consumed)
{
    return PyUnicode_DecodeUTF32Stateful(data, size, errors, order, consumed);
}

PyObject *client_final16(const char *data, Py_ssize_t size, const char *errors,
                         int *order)
{
    return PyUnicode_DecodeUTF16(data, size, errors, order);
}

PyObject *client_final32(const char *data, Py_ssize_t size, const char *errors,
                         int *order)
{
    return PyUnicode_DecodeUTF32(data, size, errors, order);
}
