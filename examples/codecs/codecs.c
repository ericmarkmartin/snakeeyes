#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_encode_ascii(PyObject *receiver)
{
    return PyUnicode_AsASCIIString(receiver);
}

PyObject *client_decode_ascii(const char *receiver, Py_ssize_t key, const char *value)
{
    return PyUnicode_DecodeASCII(receiver, key, value);
}

PyObject *client_encode_latin(PyObject *receiver)
{
    return PyUnicode_AsLatin1String(receiver);
}

PyObject *client_decode_latin(const char *receiver, Py_ssize_t key, const char *value)
{
    return PyUnicode_DecodeLatin1(receiver, key, value);
}

PyObject *client_encode_utf8(PyObject *receiver)
{
    return PyUnicode_AsUTF8String(receiver);
}

PyObject *client_decode_utf8(const char *receiver, Py_ssize_t key, const char *value)
{
    return PyUnicode_DecodeUTF8(receiver, key, value);
}

PyObject *client_encode_utf16(PyObject *receiver)
{
    return PyUnicode_AsUTF16String(receiver);
}

PyObject *client_encode_utf32(PyObject *receiver)
{
    return PyUnicode_AsUTF32String(receiver);
}

PyObject *client_encode_escape(PyObject *receiver)
{
    return PyUnicode_AsUnicodeEscapeString(receiver);
}

PyObject *client_decode_escape(const char *receiver, Py_ssize_t key, const char *value)
{
    return PyUnicode_DecodeUnicodeEscape(receiver, key, value);
}

PyObject *client_encode_raw(PyObject *receiver)
{
    return PyUnicode_AsRawUnicodeEscapeString(receiver);
}

PyObject *client_decode_raw(const char *receiver, Py_ssize_t key, const char *value)
{
    return PyUnicode_DecodeRawUnicodeEscape(receiver, key, value);
}

PyObject *client_encode_fs(PyObject *receiver)
{
    return PyUnicode_EncodeFSDefault(receiver);
}

PyObject *client_decode_utf7(const char *receiver, Py_ssize_t key, const char *value)
{
    return PyUnicode_DecodeUTF7(receiver, key, value);
}

PyObject *client_sized_bytes(const char *receiver, Py_ssize_t index)
{
    return PyBytes_FromStringAndSize(receiver, index);
}

PyObject *client_sized_array(const char *receiver, Py_ssize_t index)
{
    return PyByteArray_FromStringAndSize(receiver, index);
}

PyObject *client_sized_unicode(const char *receiver, Py_ssize_t index)
{
    return PyUnicode_FromStringAndSize(receiver, index);
}

PyObject *client_sized_fs(const char *receiver, Py_ssize_t index)
{
    return PyUnicode_DecodeFSDefaultAndSize(receiver, index);
}

PyObject *client_bytes(const char *receiver)
{
    return PyBytes_FromString(receiver);
}

PyObject *client_fs(const char *receiver)
{
    return PyUnicode_DecodeFSDefault(receiver);
}

PyObject *client_encode(PyObject *receiver, const char *key, const char *value)
{
    return PyUnicode_AsEncodedString(receiver, key, value);
}

PyObject *client_decode(const char *buf, Py_ssize_t size, const char *encoding, const char *errors)
{
    return PyUnicode_Decode(buf, size, encoding, errors);
}

PyObject *client_encode_locale(PyObject *receiver, const char *value)
{
    return PyUnicode_EncodeLocale(receiver, value);
}

PyObject *client_decode_locale(const char *receiver, const char *value)
{
    return PyUnicode_DecodeLocale(receiver, value);
}

PyObject *client_decode_locale_size(const char *receiver, Py_ssize_t key, const char *value)
{
    return PyUnicode_DecodeLocaleAndSize(receiver, key, value);
}
