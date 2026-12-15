#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_register(PyObject *receiver)
{
    return PyCodec_Register(receiver);
}

int client_unregister(PyObject *receiver)
{
    return PyCodec_Unregister(receiver);
}

int client_known(const char *receiver)
{
    return PyCodec_KnownEncoding(receiver);
}

PyObject *client_encoder(const char *receiver)
{
    return PyCodec_Encoder(receiver);
}

PyObject *client_decoder(const char *receiver)
{
    return PyCodec_Decoder(receiver);
}

PyObject *client_incremental_encoder(const char *receiver, const char *value)
{
    return PyCodec_IncrementalEncoder(receiver, value);
}

PyObject *client_incremental_decoder(const char *receiver, const char *value)
{
    return PyCodec_IncrementalDecoder(receiver, value);
}

PyObject *client_reader(const char *receiver, PyObject *key, const char *value)
{
    return PyCodec_StreamReader(receiver, key, value);
}

PyObject *client_writer(const char *receiver, PyObject *key, const char *value)
{
    return PyCodec_StreamWriter(receiver, key, value);
}

PyObject *client_encode(PyObject *receiver, const char *key, const char *value)
{
    return PyCodec_Encode(receiver, key, value);
}

PyObject *client_decode(PyObject *receiver, const char *key, const char *value)
{
    return PyCodec_Decode(receiver, key, value);
}

int client_register_error(const char *receiver, PyObject *value)
{
    return PyCodec_RegisterError(receiver, value);
}

PyObject *client_lookup_error(const char *receiver)
{
    return PyCodec_LookupError(receiver);
}

PyObject *client_install(const char *receiver, PyObject *value)
{
    if (PyCodec_RegisterError(receiver, value) == 0) {
        return PyCodec_LookupError(receiver);
    }
    return NULL;
}
