#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>

/* Exercise the cleanup client only on a dying instance. A weaklist offset
   is part of this test type, not a layout assumed by the client. */
typedef struct {
    PyObject_HEAD
    PyObject *weaklist;
} Target;

void client_clear_weakrefs(PyObject *receiver);

static void deallocate(PyObject *obj)
{
    PyTypeObject *type = Py_TYPE(obj);
    freefunc free_slot = (freefunc)PyType_GetSlot(type, Py_tp_free);
    client_clear_weakrefs(obj);
    free_slot(obj);
    Py_DecRef((PyObject *)type);
}

PyObject *make_target_type(void)
{
    static PyMemberDef members[] = {
        {"__weaklistoffset__", Py_T_PYSSIZET, offsetof(Target, weaklist), Py_READONLY, NULL},
        {NULL}
    };
    static PyType_Slot slots[] = {
        {Py_tp_new, PyType_GenericNew},
        {Py_tp_members, members},
        {Py_tp_dealloc, deallocate},
        {0, NULL}
    };
    static PyType_Spec spec = {
        .name = "snakeeyes.Target",
        .basicsize = sizeof(Target),
        .flags = Py_TPFLAGS_DEFAULT,
        .slots = slots
    };
    return PyType_FromSpec(&spec);
}
