#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_split(PyObject *receiver, PyObject *value, Py_ssize_t limit)
{
    return PyUnicode_Split(receiver, value, limit);
}

PyObject *client_rsplit(PyObject *receiver, PyObject *value, Py_ssize_t limit)
{
    return PyUnicode_RSplit(receiver, value, limit);
}

PyObject *client_splitlines(PyObject *receiver, int index)
{
    return PyUnicode_Splitlines(receiver, index);
}

PyObject *client_partition(PyObject *receiver, PyObject *value)
{
    return PyUnicode_Partition(receiver, value);
}

PyObject *client_rpartition(PyObject *receiver, PyObject *value)
{
    return PyUnicode_RPartition(receiver, value);
}

PyObject *client_replace(PyObject *receiver, PyObject *old, PyObject *replacement,
                         Py_ssize_t limit)
{
    return PyUnicode_Replace(receiver, old, replacement, limit);
}

PyObject *client_join(PyObject *receiver, PyObject *value)
{
    return PyUnicode_Join(receiver, value);
}

PyObject *client_format(PyObject *receiver, PyObject *value)
{
    return PyUnicode_Format(receiver, value);
}

PyObject *client_translate(PyObject *receiver, PyObject *key, const char *value)
{
    return PyUnicode_Translate(receiver, key, value);
}

/* Use an explicit separator. Even if joining fails, release the temporary
   list without disturbing the pending exception. */
PyObject *client_rejoin(PyObject *receiver, PyObject *value, Py_ssize_t limit)
{
    PyObject *parts = PyUnicode_Split(receiver, value, limit);
    if (parts) {
        PyObject *result = PyUnicode_Join(value, parts);
        Py_DecRef(parts);
        return result;
    }
    return parts;
}
