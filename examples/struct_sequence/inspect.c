#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>

_Static_assert(sizeof(PyStructSequence_Desc) == 32 &&
               offsetof(PyStructSequence_Desc, name) == 0 &&
               offsetof(PyStructSequence_Desc, doc) == 8 &&
               offsetof(PyStructSequence_Desc, fields) == 16 &&
               offsetof(PyStructSequence_Desc, n_in_sequence) == 24, "descriptor layout");
_Static_assert(sizeof(PyStructSequence_Field) == 16 &&
               offsetof(PyStructSequence_Field, name) == 0 &&
               offsetof(PyStructSequence_Field, doc) == 8, "field layout");

PyStructSequence_Desc *descriptor(void)
{
    static PyStructSequence_Field fields[] = {
        {"first", "Visible by name and position"},
        {NULL, NULL},
        {"extra", "Hidden from ordinary tuple operations"},
        {NULL, NULL}
    };
    static PyStructSequence_Desc desc = {"snakeeyes.Row", "Example row", fields, 2};
    fields[1].name = PyStructSequence_UnnamedField;
    return &desc;
}

PyObject *acquire(PyObject *value)
{
    return Py_NewRef(value);
}

PyObject *publish(PyObject *row)
{
    return row;
}
