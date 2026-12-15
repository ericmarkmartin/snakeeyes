#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_error(PyObject *, PyMethodDef *);

static PyObject *owner(PyObject *self, PyObject *ignored)
{
    (void)ignored;
    return Py_NewRef(self);
}

static PyObject *echo(PyObject *self, PyObject *value)
{
    (void)self;
    return Py_NewRef(value);
}

static PyMethodDef ordinary[] = {
    {"owner", owner, METH_NOARGS, "Get the owner."},
    {"echo", echo, METH_O, NULL},
    {NULL, NULL, 0, NULL}
};

static PyMethodDef rejected[] = {
    {"before", owner, METH_NOARGS, NULL},
    {"bad", owner, METH_NOARGS | METH_CLASS, NULL},
    {"after", owner, METH_NOARGS, NULL},
    {NULL, NULL, 0, NULL}
};

static PyMethodDef static_method[] = {
    {"stat", owner, METH_NOARGS | METH_STATIC, NULL},
    {NULL, NULL, 0, NULL}
};

static PyMethodDef empty[] = {{NULL, NULL, 0, NULL}};

static PyMethodDef malformed[] = {
    {"bad", owner, 0, NULL},
    {NULL, NULL, 0, NULL}
};

static PyMethodDef repeated[] = {
    {"same", owner, METH_NOARGS, NULL},
    {"same", echo, METH_O, NULL},
    {NULL, NULL, 0, NULL}
};

PyMethodDef *inspect_table(int which)
{
    switch (which) {
        case 0: return ordinary;
        case 1: return rejected;
        case 2: return static_method;
        case 3: return empty;
        case 4: return malformed;
        case 5: return repeated;
        default: return NULL;
    }
}

PyObject *inspect_error(PyObject *module, PyMethodDef *methods)
{
    PyObject *error = client_error(module, methods);
    if (error == NULL && !PyErr_Occurred())
        Py_RETURN_NONE;
    return error;
}
