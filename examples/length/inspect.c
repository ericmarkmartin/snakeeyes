#define Py_LIMITED_API 0x030D0000
#include <Python.h>

extern Py_ssize_t client_append_box_length(PyObject *);

/* Native registration fixture. The slot itself lives in length.c. */
PyObject *make_append_box_type(void)
{
    static PyType_Slot slots[] = {
        {Py_sq_length, client_append_box_length},
        {0, NULL},
    };
    PyType_Spec spec = {
        .name = "snakeeyes.AppendBox",
        .flags = Py_TPFLAGS_DEFAULT,
        .slots = slots,
    };
    PyObject *bases = PyTuple_Pack(1, &PyList_Type);
    if (!bases) {
        return NULL;
    }
    PyObject *type = PyType_FromSpecWithBases(&spec, bases);
    Py_DecRef(bases);
    return type;
}
