#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_as_int(PyObject *receiver)
{
    return PyLong_AsInt(receiver);
}

long client_as_long(PyObject *receiver)
{
    return PyLong_AsLong(receiver);
}

long long client_as_ll(PyObject *receiver)
{
    return PyLong_AsLongLong(receiver);
}

long client_long_overflow(PyObject *receiver, int *value)
{
    return PyLong_AsLongAndOverflow(receiver, value);
}

long long client_ll_overflow(PyObject *receiver, int *value)
{
    return PyLong_AsLongLongAndOverflow(receiver, value);
}

size_t client_as_size(PyObject *receiver)
{
    return PyLong_AsSize_t(receiver);
}

unsigned long client_as_ulong(PyObject *receiver)
{
    return PyLong_AsUnsignedLong(receiver);
}

unsigned long long client_as_ull(PyObject *receiver)
{
    return PyLong_AsUnsignedLongLong(receiver);
}

unsigned long client_ulong_mask(PyObject *receiver)
{
    return PyLong_AsUnsignedLongMask(receiver);
}

unsigned long long client_ull_mask(PyObject *receiver)
{
    return PyLong_AsUnsignedLongLongMask(receiver);
}

PyObject *client_from_long(long value)
{
    return PyLong_FromLong(value);
}

PyObject *client_from_ll(long long value)
{
    return PyLong_FromLongLong(value);
}

PyObject *client_from_ssize(Py_ssize_t value)
{
    return PyLong_FromSsize_t(value);
}

PyObject *client_from_ulong(unsigned long value)
{
    return PyLong_FromUnsignedLong(value);
}

PyObject *client_from_ull(unsigned long long value)
{
    return PyLong_FromUnsignedLongLong(value);
}

PyObject *client_from_size(size_t value)
{
    return PyLong_FromSize_t(value);
}

PyObject *client_from_bool(long value)
{
    return PyBool_FromLong(value);
}

/* A failed __index__ leaves an exception pending and initializes flag to 0. */
int client_overflow_direction(PyObject *receiver)
{
    int flag;
    PyLong_AsLongAndOverflow(receiver, &flag);
    return flag;
}
