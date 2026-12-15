#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_create(const char *encoding, const char *buf, Py_ssize_t size,
                        Py_ssize_t start, Py_ssize_t end, const char *reason)
{
    return PyUnicodeDecodeError_Create(encoding, buf, size, start, end, reason);
}

PyObject *client_decode_encoding(PyObject *receiver)
{
    return PyUnicodeDecodeError_GetEncoding(receiver);
}

PyObject *client_decode_object(PyObject *receiver)
{
    return PyUnicodeDecodeError_GetObject(receiver);
}

PyObject *client_decode_reason(PyObject *receiver)
{
    return PyUnicodeDecodeError_GetReason(receiver);
}

int client_decode_start(PyObject *receiver, Py_ssize_t *value)
{
    return PyUnicodeDecodeError_GetStart(receiver, value);
}

int client_decode_set_start(PyObject *receiver, Py_ssize_t index)
{
    return PyUnicodeDecodeError_SetStart(receiver, index);
}

int client_decode_end(PyObject *receiver, Py_ssize_t *value)
{
    return PyUnicodeDecodeError_GetEnd(receiver, value);
}

int client_decode_set_end(PyObject *receiver, Py_ssize_t index)
{
    return PyUnicodeDecodeError_SetEnd(receiver, index);
}

int client_decode_set_reason(PyObject *receiver, const char *value)
{
    return PyUnicodeDecodeError_SetReason(receiver, value);
}

PyObject *client_encode_encoding(PyObject *receiver)
{
    return PyUnicodeEncodeError_GetEncoding(receiver);
}

PyObject *client_encode_object(PyObject *receiver)
{
    return PyUnicodeEncodeError_GetObject(receiver);
}

PyObject *client_encode_reason(PyObject *receiver)
{
    return PyUnicodeEncodeError_GetReason(receiver);
}

int client_encode_start(PyObject *receiver, Py_ssize_t *value)
{
    return PyUnicodeEncodeError_GetStart(receiver, value);
}

int client_encode_set_start(PyObject *receiver, Py_ssize_t index)
{
    return PyUnicodeEncodeError_SetStart(receiver, index);
}

int client_encode_end(PyObject *receiver, Py_ssize_t *value)
{
    return PyUnicodeEncodeError_GetEnd(receiver, value);
}

int client_encode_set_end(PyObject *receiver, Py_ssize_t index)
{
    return PyUnicodeEncodeError_SetEnd(receiver, index);
}

int client_encode_set_reason(PyObject *receiver, const char *value)
{
    return PyUnicodeEncodeError_SetReason(receiver, value);
}

PyObject *client_translate_object(PyObject *receiver)
{
    return PyUnicodeTranslateError_GetObject(receiver);
}

PyObject *client_translate_reason(PyObject *receiver)
{
    return PyUnicodeTranslateError_GetReason(receiver);
}

int client_translate_start(PyObject *receiver, Py_ssize_t *value)
{
    return PyUnicodeTranslateError_GetStart(receiver, value);
}

int client_translate_set_start(PyObject *receiver, Py_ssize_t index)
{
    return PyUnicodeTranslateError_SetStart(receiver, index);
}

int client_translate_end(PyObject *receiver, Py_ssize_t *value)
{
    return PyUnicodeTranslateError_GetEnd(receiver, value);
}

int client_translate_set_end(PyObject *receiver, Py_ssize_t index)
{
    return PyUnicodeTranslateError_SetEnd(receiver, index);
}

int client_translate_set_reason(PyObject *receiver, const char *value)
{
    return PyUnicodeTranslateError_SetReason(receiver, value);
}

/* Setters store the signed position verbatim. Getters clip it against
   the current byte or code-point length. */
int client_decode_roundtrip(PyObject *receiver, Py_ssize_t key, Py_ssize_t *value)
{
    PyUnicodeDecodeError_SetStart(receiver, key);
    return PyUnicodeDecodeError_GetStart(receiver, value);
}

int client_encode_roundtrip(PyObject *receiver, Py_ssize_t key, Py_ssize_t *value)
{
    PyUnicodeEncodeError_SetEnd(receiver, key);
    return PyUnicodeEncodeError_GetEnd(receiver, value);
}
