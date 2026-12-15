#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_callable(PyObject *receiver)
{
    return PyCallable_Check(receiver);
}

int client_sequence(PyObject *receiver)
{
    return PySequence_Check(receiver);
}

int client_mapping(PyObject *receiver)
{
    return PyMapping_Check(receiver);
}

int client_number(PyObject *receiver)
{
    return PyNumber_Check(receiver);
}

int client_index(PyObject *receiver)
{
    return PyIndex_Check(receiver);
}

int client_iterator(PyObject *receiver)
{
    return PyIter_Check(receiver);
}

int client_async_iterator(PyObject *receiver)
{
    return PyAIter_Check(receiver);
}

int client_buffer(PyObject *receiver)
{
    return PyObject_CheckBuffer(receiver);
}

/* A second structural test is redundant for indexable objects and
   must be skipped when the first check fails. */
int client_index_number(PyObject *receiver)
{
    if (PyIndex_Check(receiver)) {
        return PyNumber_Check(receiver);
    }
    return 0;
}
