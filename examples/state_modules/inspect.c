#define Py_LIMITED_API 0x030D0000
#include <Python.h>

static PyModuleDef legacy = {
    PyModuleDef_HEAD_INIT, .m_name = "snakeeyes_legacy", .m_size = -1
};
static PyModuleDef_Slot empty_slots[] = {{0, NULL}};
static PyModuleDef multi = {
    PyModuleDef_HEAD_INIT, .m_name = "snakeeyes_multi", .m_slots = empty_slots
};
static PyModuleDef unused = {
    PyModuleDef_HEAD_INIT, .m_name = "snakeeyes_unused", .m_size = -1
};

PyObject *client_retain(PyModuleDef *);

PyModuleDef *inspect_definition(int which)
{
    if (which == 2)
        return &unused;
    return which ? &multi : &legacy;
}

PyObject *inspect_create(void)
{
    return PyModule_Create(&legacy);
}

PyObject *inspect_initialize(PyModuleDef *def)
{
    return PyModuleDef_Init(def);
}

PyObject *inspect_saved(PyModuleDef *def, PyObject *saved, PyObject **item)
{
    PyErr_SetRaisedException(Py_NewRef(saved));
    *item = client_retain(def);
    return PyErr_GetRaisedException();
}
