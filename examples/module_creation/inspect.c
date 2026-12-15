#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>

_Static_assert(PYTHON_ABI_VERSION == 3 && PYTHON_API_VERSION == 1013, "API versions");
_Static_assert(sizeof(PyModuleDef) == 104, "module definition");
_Static_assert(offsetof(PyModuleDef, m_name) == 40, "name");
_Static_assert(offsetof(PyModuleDef, m_doc) == 48, "documentation");
_Static_assert(offsetof(PyModuleDef, m_size) == 56, "state size");
_Static_assert(offsetof(PyModuleDef, m_methods) == 64, "methods");
_Static_assert(offsetof(PyModuleDef, m_slots) == 72, "slots");
_Static_assert(offsetof(PyModuleDef, m_traverse) == 80, "traverse");
_Static_assert(offsetof(PyModuleDef, m_clear) == 88, "clear");
_Static_assert(offsetof(PyModuleDef, m_free) == 96, "free");
_Static_assert(sizeof(PyModuleDef_Slot) == 16, "slot size");
_Static_assert(offsetof(PyModuleDef_Slot, slot) == 0, "slot id");
_Static_assert(offsetof(PyModuleDef_Slot, value) == 8, "slot value");

static PyObject *owner(PyObject *self, PyObject *ignored)
{
    (void)ignored;
    return Py_NewRef(self);
}

static PyMethodDef methods[] = {
    {"owner", owner, METH_NOARGS, NULL},
    {NULL, NULL, 0, NULL}
};

static PyObject *custom(PyObject *spec, PyModuleDef *def)
{
    (void)def;
    PyObject *factory = PyObject_GetAttrString(spec, "make");
    if (!factory)
        return NULL;
    PyObject *out = PyObject_CallNoArgs(factory);
    Py_DecRef(factory);
    return out;
}

static PyObject *silent(PyObject *spec, PyModuleDef *def)
{
    (void)spec;
    (void)def;
    return NULL;
}

static PyObject *unreported(PyObject *spec, PyModuleDef *def)
{
    PyObject *out = custom(spec, def);
    if (out)
        PyErr_SetString(PyExc_LookupError, "create callback");
    return out;
}

static int forbidden(PyObject *module)
{
    (void)module;
    PyErr_SetString(PyExc_AssertionError, "exec during creation");
    return -1;
}

static int clear(PyObject *module)
{
    (void)module;
    return 0;
}

static PyModuleDef_Slot empty[] = {{0, NULL}};
static PyModuleDef_Slot standard[] = {
    {Py_mod_exec, forbidden},
    {Py_mod_multiple_interpreters, Py_MOD_MULTIPLE_INTERPRETERS_NOT_SUPPORTED},
    {Py_mod_gil, Py_MOD_GIL_NOT_USED},
    {Py_mod_exec, forbidden},
    {0, NULL}
};
static PyModuleDef_Slot create[] = {{Py_mod_create, custom}, {0, NULL}};
static PyModuleDef_Slot create_exec[] = {
    {Py_mod_create, custom}, {Py_mod_exec, forbidden}, {0, NULL}
};
static PyModuleDef_Slot no_error[] = {{Py_mod_create, silent}, {0, NULL}};
static PyModuleDef_Slot with_error[] = {{Py_mod_create, unreported}, {0, NULL}};
static PyModuleDef_Slot invalid[] = {{Py_mod_create, custom}, {-8, NULL}, {0, NULL}};
static PyModuleDef_Slot two_creates[] = {
    {Py_mod_create, custom}, {Py_mod_create, silent}, {0, NULL}
};
static PyModuleDef_Slot two_flags[] = {
    {Py_mod_gil, Py_MOD_GIL_USED}, {Py_mod_gil, Py_MOD_GIL_NOT_USED}, {0, NULL}
};
static PyModuleDef_Slot two_modes[] = {
    {Py_mod_multiple_interpreters, Py_MOD_MULTIPLE_INTERPRETERS_NOT_SUPPORTED},
    {Py_mod_multiple_interpreters, Py_MOD_PER_INTERPRETER_GIL_SUPPORTED},
    {0, NULL}
};

static PyModuleDef defs[] = {
    {PyModuleDef_HEAD_INIT, .m_name = "legacy", .m_size = 8, .m_methods = methods,
        .m_doc = "From the definition."},
    {PyModuleDef_HEAD_INIT, .m_name = "zero"},
    {PyModuleDef_HEAD_INIT, .m_name = "negative", .m_size = -1},
    {PyModuleDef_HEAD_INIT, .m_name = "empty", .m_slots = empty},
    {PyModuleDef_HEAD_INIT, .m_name = "ignored", .m_size = 8, .m_slots = standard,
        .m_doc = "After allocation.", .m_methods = methods},
    {PyModuleDef_HEAD_INIT, .m_name = "custom", .m_slots = create, .m_methods = methods,
        .m_doc = "After custom creation."},
    {PyModuleDef_HEAD_INIT, .m_name = "state", .m_slots = create, .m_size = 1},
    {PyModuleDef_HEAD_INIT, .m_name = "hooks", .m_slots = create, .m_clear = clear},
    {PyModuleDef_HEAD_INIT, .m_name = "execute", .m_slots = create_exec},
    {PyModuleDef_HEAD_INIT, .m_name = "silent", .m_slots = no_error},
    {PyModuleDef_HEAD_INIT, .m_name = "unreported", .m_slots = with_error},
    {PyModuleDef_HEAD_INIT, .m_name = "invalid", .m_slots = invalid},
    {PyModuleDef_HEAD_INIT, .m_name = "duplicate", .m_slots = two_creates},
    {PyModuleDef_HEAD_INIT, .m_name = "gil", .m_slots = two_flags},
    {PyModuleDef_HEAD_INIT, .m_name = "support", .m_slots = two_modes},
    {PyModuleDef_HEAD_INIT, .m_name = "invalid_doc", .m_doc = "\xff"},
    {PyModuleDef_HEAD_INIT, .m_name = "\xff"},
};

PyModuleDef *inspect_record(unsigned index)
{
    return index < sizeof(defs) / sizeof(*defs) ? &defs[index] : NULL;
}

Py_ssize_t inspect_index(PyModuleDef *def)
{
    return def->m_base.m_index;
}

PyModuleDef *inspect_definition(PyObject *module)
{
    return PyModule_GetDef(module);
}

void *inspect_state(PyObject *module)
{
    return PyModule_GetState(module);
}
