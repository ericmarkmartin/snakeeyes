#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>

_Static_assert(sizeof(PyModuleDef) == 104 && _Alignof(PyModuleDef) == 8, "PyModuleDef");
_Static_assert(sizeof(PyModuleDef_Base) == 40, "PyModuleDef_Base");
_Static_assert(offsetof(PyModuleDef, m_base) == 0, "base");
_Static_assert(offsetof(PyModuleDef_Base, ob_base) == 0, "header");
_Static_assert(offsetof(PyModuleDef_Base, m_init) == 16, "init");
_Static_assert(offsetof(PyModuleDef_Base, m_index) == 24, "index");
_Static_assert(offsetof(PyModuleDef_Base, m_copy) == 32, "copy");
_Static_assert(offsetof(PyModuleDef, m_slots) == 72, "slots");

static PyModuleDef first = {PyModuleDef_HEAD_INIT, .m_name = "first"};
static PyModuleDef second = {PyModuleDef_HEAD_INIT, .m_name = "second"};

PyObject *client_repeat(PyModuleDef *);

PyModuleDef *inspect_record(int which)
{
    return which ? &second : &first;
}

int inspect_header(PyModuleDef *def, int active)
{
    PyObject *obj = (PyObject *)def;
    return Py_REFCNT(obj) == 4294967295L &&
           Py_TYPE(obj) == (active ? &PyModuleDef_Type : NULL) &&
           def->m_base.m_init == NULL && !def->m_base.m_copy &&
           (active ? def->m_base.m_index > 0 : def->m_base.m_index == 0);
}

PyObject *inspect_saved(PyModuleDef *def, PyObject *saved)
{
    PyErr_SetRaisedException(Py_NewRef(saved));
    PyObject *out = client_repeat(def);
    if (out != (PyObject *)def)
        return NULL;
    return PyErr_GetRaisedException();
}
