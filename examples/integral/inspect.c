#define Py_LIMITED_API 0x030D0000
#include <Python.h>

/* A short-lived __index__ result records the pending indicator when
   tp_finalize runs. Reading PyErr_Occurred leaves the indicator alone. */
static int finalized = 0;

static void inspect_finalize(PyObject *value)
{
    (void)value;
    if (finalized != 0) {
        finalized = -1;
        return;
    }
    finalized = PyErr_Occurred() == NULL ? 1 : 2;
}

int inspect_finalized(void)
{
    int result = finalized;
    finalized = 0;
    return result;
}

PyObject *inspect_integer_type(void)
{
    static PyType_Slot slots[] = {
        {Py_tp_finalize, inspect_finalize},
        {0, NULL}
    };
    static PyType_Spec spec = {
        "snakeeyes.ObservedInt", 0, 0, Py_TPFLAGS_DEFAULT, slots
    };
    return PyType_FromSpecWithBases(&spec, (PyObject *)&PyLong_Type);
}
