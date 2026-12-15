#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>

_Static_assert(sizeof(PyType_Spec) == 32 && _Alignof(PyType_Spec) == 8, "spec layout");
_Static_assert(offsetof(PyType_Spec, name) == 0 && offsetof(PyType_Spec, basicsize) == 8 &&
               offsetof(PyType_Spec, itemsize) == 12 && offsetof(PyType_Spec, flags) == 16 &&
               offsetof(PyType_Spec, slots) == 24, "spec offsets");
_Static_assert(sizeof(PyType_Slot) == 16 && _Alignof(PyType_Slot) == 8 &&
               offsetof(PyType_Slot, slot) == 0 && offsetof(PyType_Slot, pfunc) == 8,
               "slot layout");
_Static_assert(Py_TPFLAGS_DEFAULT == 0 && Py_sq_length == 45 &&
               Py_tp_base == 48 && Py_tp_bases == 49, "slot IDs and flags");

static Py_ssize_t seven(PyObject *self)
{
    return 7;
}

void *seven_ptr(void)
{
    return seven;
}

PyObject *associated_module(PyTypeObject *type)
{
    return PyType_GetModule(type);
}

Py_ssize_t extension_size(PyTypeObject *type)
{
    return PyType_GetTypeDataSize(type);
}
