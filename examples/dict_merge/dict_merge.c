#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_merge(PyObject *receiver, PyObject *value, int replace)
{
    return PyDict_Merge(receiver, value, replace);
}

int client_merge_pairs(PyObject *receiver, PyObject *value, int replace)
{
    return PyDict_MergeFromSeq2(receiver, value, replace);
}

int client_update(PyObject *receiver, PyObject *value)
{
    return PyDict_Update(receiver, value);
}

/* Preserve existing values and the first default for each new key.
   Apply explicit changes only after processing every default. */
int client_apply_layers(PyObject *receiver, PyObject *key, PyObject *value)
{
    if (PyDict_MergeFromSeq2(receiver, key, 0)) {
        return -1;
    }
    return PyDict_Update(receiver, value);
}
