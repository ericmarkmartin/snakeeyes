#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_info(void)
{
    return PyLong_GetInfo();
}

PyObject *client_parse(const char *input, char **end, int base)
{
    return PyLong_FromString(input, end, base);
}

PyObject *client_decimal(const char *receiver)
{
    return PyLong_FromString(receiver, NULL, 10);
}

PyObject *client_from_pointer(void *receiver)
{
    return PyLong_FromVoidPtr(receiver);
}

void *client_as_pointer(PyObject *receiver)
{
    return PyLong_AsVoidPtr(receiver);
}

void *client_roundtrip(void *receiver)
{
    PyObject *holder = PyLong_FromVoidPtr(receiver);
    if (holder) {
        void *out = PyLong_AsVoidPtr(holder);
        Py_DecRef(holder);
        return out;
    }
    return NULL;
}
