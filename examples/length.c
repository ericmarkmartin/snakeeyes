#define Py_LIMITED_API 0x030D0000
#include <Python.h>

Py_ssize_t client_length(PyObject *receiver)
{
    return PyObject_Size(receiver);
}

static Py_ssize_t box_length(PyObject *self)
{
    (void)self;
    return 7;
}

PyObject *make_box_type(void)
{
    static PyType_Slot slots[] = {
        {Py_sq_length, box_length},
        {0, NULL}
    };
    static PyType_Spec spec = {
        .name = "snakiris.Box",
        .flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_IMMUTABLETYPE,
        .slots = slots
    };
    return PyType_FromSpec(&spec);
}
