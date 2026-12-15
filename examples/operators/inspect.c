#define Py_LIMITED_API 0x030D0000
#include <Python.h>

/* Native-only fixtures. The left operand is a list recording each
   attempted power slot. The right slot accepts on the third attempt overall. */
static PyObject *record_attempt(PyObject *x, int which)
{
    PyObject *marker = PyLong_FromLong(which);
    if (!marker) {
        return NULL;
    }
    int status = PyList_Append(x, marker);
    Py_DecRef(marker);
    if (status < 0) {
        return NULL;
    }
    if (which == 2 && PyList_Size(x) == 3) {
        return Py_NewRef(x);
    }
    return Py_NewRef(Py_NotImplemented);
}

static PyObject *left_power(PyObject *x, PyObject *y, PyObject *z)
{
    (void)y;
    (void)z;
    return record_attempt(x, 1);
}

static PyObject *right_power(PyObject *x, PyObject *y, PyObject *z)
{
    (void)y;
    (void)z;
    return record_attempt(x, 2);
}

PyObject *make_power_type(PyObject *base, int derived)
{
    static PyType_Slot left[] = {{Py_nb_power, left_power}, {0, NULL}};
    static PyType_Slot right[] = {{Py_nb_power, right_power}, {0, NULL}};
    PyType_Spec spec = {
        .name = derived ? "operators.RightPower" : "operators.LeftPower",
        .flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
        .slots = derived ? right : left,
    };
    PyObject *bases = PyTuple_Pack(1, base);
    if (!bases) {
        return NULL;
    }
    PyObject *type = PyType_FromSpecWithBases(&spec, bases);
    Py_DecRef(bases);
    return type;
}
