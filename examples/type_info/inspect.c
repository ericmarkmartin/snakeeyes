#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>

_Static_assert(_Alignof(max_align_t) == 16, "type data alignment");
_Static_assert(Py_am_send == 81, "last slot in CPython 3.13");

static PyModuleDef definition = {
    PyModuleDef_HEAD_INIT, .m_name = "example", .m_size = sizeof(int)
};
static PyModuleDef other = {
    PyModuleDef_HEAD_INIT, .m_name = "other", .m_size = 0
};

PyModuleDef *module_def(int match)
{
    return match ? &definition : &other;
}

PyObject *make_module(void)
{
    return PyModule_Create(&definition);
}

void *get_state(PyObject *module)
{
    return PyModule_GetState(module);
}

PyObject *make_class(PyObject *module)
{
    static PyType_Slot slots[] = {
        {Py_tp_new, PyType_GenericNew},
        {0, NULL}
    };
    static PyType_Spec spec = {
        .name = "example.Extended",
        .basicsize = -17,
        .flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
        .slots = slots
    };
    return PyType_FromModuleAndSpec(module, &spec, NULL);
}

int new_slot(void)
{
    return Py_tp_new;
}

int empty_slot(void)
{
    return Py_sq_length;
}

void *expected_new(void)
{
    return PyType_GenericNew;
}
