#define Py_LIMITED_API 0x030D0000
#include <Python.h>

extern Py_ssize_t client_append_box_length(PyObject *);
extern int client_append_box_truth(PyObject *);

/* Native registration fixtures. The slots themselves live in length.c. */
static PyObject *list_subtype(PyType_Spec *spec)
{
    PyObject *bases = PyTuple_Pack(1, &PyList_Type);
    if (!bases) {
        return NULL;
    }
    PyObject *type = PyType_FromSpecWithBases(spec, bases);
    Py_DecRef(bases);
    return type;
}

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
    return list_subtype(&spec);
}

PyObject *make_truth_box_type(void)
{
    static PyType_Slot slots[] = {
        {Py_sq_length, client_append_box_length},
        {Py_nb_bool, client_append_box_truth},
        {0, NULL},
    };
    PyType_Spec spec = {
        .name = "snakeeyes.TruthBox",
        .flags = Py_TPFLAGS_DEFAULT,
        .slots = slots,
    };
    return list_subtype(&spec);
}
