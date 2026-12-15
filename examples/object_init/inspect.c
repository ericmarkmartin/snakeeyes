#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <string.h>

/* Native fixtures for the x86-64 release build modeled by the binding. */
_Static_assert(sizeof(PyObject) == 16 && sizeof(PyVarObject) == 24,
               "unexpected object headers");
_Static_assert(sizeof(void *) == 8 && sizeof(Py_ssize_t) == 8,
               "unexpected size or pointer width");

static Py_ssize_t last_count = -1;

static PyObject *record_alloc(PyTypeObject *type, Py_ssize_t count)
{
    last_count = count;
    return PyType_GenericAlloc(type, count);
}

Py_ssize_t observed_count(void)
{
    return last_count;
}

PyObject *make_fixture(int kind)
{
    static PyType_Slot plain[] = {{0, NULL}};
    static PyType_Slot custom[] = {{Py_tp_alloc, record_alloc}, {0, NULL}};
    static PyType_Spec specs[] = {
        {"snakeeyes.Empty", sizeof(PyObject), 0, Py_TPFLAGS_DEFAULT, plain},
        {"snakeeyes.Payload", sizeof(PyObject) + 8, 0, Py_TPFLAGS_DEFAULT, plain},
        {"snakeeyes.Items", sizeof(PyVarObject), 1, Py_TPFLAGS_DEFAULT, plain},
        {"snakeeyes.Custom", sizeof(PyVarObject), 1, Py_TPFLAGS_DEFAULT, custom},
    };
    return PyType_FromSpec(&specs[kind]);
}

void *filled_block(size_t size)
{
    void *block = PyObject_Malloc(size);
    if (block == NULL)
        return PyErr_NoMemory();
    return memset(block, 0x56, size);
}

Py_ssize_t observed_size(PyObject *instance)
{
    return Py_SIZE(instance);
}
