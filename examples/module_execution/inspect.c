#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_error(PyObject *, PyModuleDef *);

static unsigned finalized;

static void count_free(void *module)
{
    (void)module;
    finalized++;
}

static int append(PyObject *module, unsigned digit)
{
    unsigned char *bytes = PyModule_GetState(module);
    if (!bytes) {
        PyErr_SetString(PyExc_AssertionError, "no module state");
        return -1;
    }
    bytes[0] = (unsigned char)(10u * bytes[0] + digit);
    return 0;
}

static int first(PyObject *module)
{
    return append(module, 1);
}

static int second(PyObject *module)
{
    return append(module, 2);
}

static int failure(PyObject *module)
{
    (void)module;
    PyErr_SetString(PyExc_IndexError, "failed callback");
    return 5;
}

static int silent(PyObject *module)
{
    (void)module;
    return -1;
}

static int unreported(PyObject *module)
{
    (void)module;
    PyErr_SetString(PyExc_LookupError, "exception on success");
    return 0;
}

static PyObject *bad_factory(PyObject *spec, PyModuleDef *def)
{
    (void)spec;
    (void)def;
    PyErr_SetString(PyExc_ValueError, "creation failed");
    return NULL;
}

static PyModuleDef_Slot ordered[] = {
    {Py_mod_exec, first},
    {Py_mod_multiple_interpreters, Py_MOD_MULTIPLE_INTERPRETERS_SUPPORTED},
    {Py_mod_gil, Py_MOD_GIL_USED},
    {Py_mod_exec, second},
    {0, NULL}
};
static PyModuleDef_Slot failed[] = {
    {Py_mod_exec, first}, {Py_mod_exec, failure}, {Py_mod_exec, second}, {0, NULL}
};
static PyModuleDef_Slot no_error[] = {{Py_mod_exec, silent}, {0, NULL}};
static PyModuleDef_Slot mismatch[] = {{Py_mod_exec, unreported}, {0, NULL}};
static PyModuleDef_Slot invalid[] = {
    {Py_mod_exec, second}, {47, NULL}, {Py_mod_exec, first}, {0, NULL}
};
static PyModuleDef_Slot creation[] = {
    {Py_mod_create, bad_factory}, {Py_mod_exec, first}, {0, NULL}
};
static PyModuleDef_Slot ignored[] = {
    {Py_mod_create, bad_factory}, {Py_mod_create, bad_factory},
    {Py_mod_gil, Py_MOD_GIL_USED}, {Py_mod_gil, Py_MOD_GIL_USED},
    {Py_mod_exec, second}, {0, NULL}
};

static PyModuleDef defs[] = {
    {PyModuleDef_HEAD_INIT, .m_name = "empty"},
    {PyModuleDef_HEAD_INIT, .m_name = "legacy", .m_size = -1},
    {PyModuleDef_HEAD_INIT, .m_name = "ordered", .m_size = 8, .m_slots = ordered, .m_free = count_free},
    {PyModuleDef_HEAD_INIT, .m_name = "failed", .m_size = 8, .m_slots = failed, .m_free = count_free},
    {PyModuleDef_HEAD_INIT, .m_name = "silent", .m_slots = no_error},
    {PyModuleDef_HEAD_INIT, .m_name = "mismatch", .m_slots = mismatch},
    {PyModuleDef_HEAD_INIT, .m_name = "invalid", .m_size = 8, .m_slots = invalid},
    {PyModuleDef_HEAD_INIT, .m_name = "create", .m_size = 8, .m_slots = creation, .m_free = count_free},
    {PyModuleDef_HEAD_INIT, .m_name = "ignored", .m_size = 8, .m_slots = ignored},
};

PyModuleDef *inspect_record(unsigned index)
{
    return index < sizeof(defs) / sizeof(*defs) ? &defs[index] : NULL;
}

void *inspect_state(PyObject *module)
{
    return PyModule_GetState(module);
}

unsigned inspect_frees(void)
{
    return finalized;
}

PyObject *inspect_error(PyObject *module, PyModuleDef *def)
{
    PyObject *out = client_error(module, def);
    if (!out && !PyErr_Occurred())
        Py_RETURN_NONE;
    return out;
}
