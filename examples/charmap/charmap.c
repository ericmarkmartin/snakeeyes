#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_build(PyObject *receiver)
{
    return PyUnicode_BuildEncodingMap(receiver);
}

PyObject *client_encode(PyObject *receiver, PyObject *value)
{
    return PyUnicode_AsCharmapString(receiver, value);
}

PyObject *client_decode(const char *data, Py_ssize_t size, PyObject *mapping,
                        const char *errors)
{
    return PyUnicode_DecodeCharmap(data, size, mapping, errors);
}

const char *client_default(void)
{
    return PyUnicode_GetDefaultEncoding();
}

PyObject *client_from_object(PyObject *receiver, const char *key, const char *value)
{
    return PyUnicode_FromEncodedObject(receiver, key, value);
}

PyObject *client_default_decode(PyObject *receiver)
{
    return PyUnicode_FromEncodedObject(receiver, PyUnicode_GetDefaultEncoding(), NULL);
}

/* The four deprecated registry adapters remain part of the Limited API. */
#ifdef __GNUC__
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
PyObject *client_as_encoded_object(PyObject *receiver, const char *key, const char *value)
{
    return PyUnicode_AsEncodedObject(receiver, key, value);
}

PyObject *client_as_decoded_object(PyObject *receiver, const char *key, const char *value)
{
    return PyUnicode_AsDecodedObject(receiver, key, value);
}

PyObject *client_as_encoded_unicode(PyObject *receiver, const char *key, const char *value)
{
    return PyUnicode_AsEncodedUnicode(receiver, key, value);
}

PyObject *client_as_decoded_unicode(PyObject *receiver, const char *key, const char *value)
{
    return PyUnicode_AsDecodedUnicode(receiver, key, value);
}
#ifdef __GNUC__
#pragma GCC diagnostic pop
#endif
