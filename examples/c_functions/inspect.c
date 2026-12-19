#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <stddef.h>

/* These declarations have static storage duration. The function object
   uses the same record after the constructor returns. */
_Static_assert(sizeof(PyMethodDef) == 32 && _Alignof(PyMethodDef) == 8, "method layout");
_Static_assert(offsetof(PyMethodDef, ml_name) == 0 &&
               offsetof(PyMethodDef, ml_meth) == 8 &&
               offsetof(PyMethodDef, ml_flags) == 16 &&
               offsetof(PyMethodDef, ml_doc) == 24, "method fields");
_Static_assert((METH_VARARGS | METH_KEYWORDS | METH_NOARGS | METH_O |
                METH_FASTCALL | METH_METHOD) == 655, "call mask");
_Static_assert(METH_VARARGS == 1 && METH_KEYWORDS == 2 && METH_NOARGS == 4 &&
               METH_O == 8 && METH_CLASS == 16 && METH_STATIC == 32 &&
               METH_COEXIST == 64 && METH_FASTCALL == 128 && METH_METHOD == 512,
               "public method flags");

extern PyObject *client_echo(PyObject *, PyObject *);
extern PyObject *client_relay(PyObject *, PyObject *);

static PyObject *self_or_none(PyObject *self, PyObject *ignored)
{
    return Py_NewRef(self ? self : Py_None);
}

static PyObject *definer(PyObject *self, PyTypeObject *cls, PyObject *const *args,
                         size_t n, PyObject *keys)
{
    return Py_NewRef((PyObject *)cls);
}

static PyObject *args_and_keys(PyObject *self, PyObject *args, PyObject *kwargs)
{
    return PyTuple_Pack(2, args, kwargs ? kwargs : Py_None);
}

static PyObject *count(PyObject *self, PyObject *const *args, Py_ssize_t n)
{
    return PyLong_FromSsize_t(n);
}

static PyObject *keys(PyObject *self, PyObject *const *args, Py_ssize_t n,
                      PyObject *names)
{
    return Py_NewRef(names ? names : Py_None);
}

static PyMethodDef methods[] = {
    {"echo", client_echo, METH_O, "Return the input."},
    {"who", self_or_none, METH_NOARGS, NULL},
    {"static", self_or_none, METH_NOARGS | METH_STATIC, NULL},
    {"definer", _PyCFunction_CAST(definer), METH_METHOD | METH_FASTCALL | METH_KEYWORDS, NULL},
    {"bad", client_echo, METH_NOARGS | METH_O, NULL},
    {"arguments", client_echo, METH_VARARGS, NULL},
    {"arguments_and_keys", _PyCFunction_CAST(args_and_keys), METH_VARARGS | METH_KEYWORDS, NULL},
    {"count", _PyCFunction_CAST(count), METH_FASTCALL, NULL},
    {"keys", _PyCFunction_CAST(keys), METH_FASTCALL | METH_KEYWORDS, NULL},
    {"relay", client_relay, METH_O, "Invoke the callback with no arguments."},
    {NULL, NULL, 0, NULL},
};

PyMethodDef *inspect_method(unsigned index)
{
    return &methods[index];
}

PyCFunction inspect_echo(void)
{
    return client_echo;
}

/* The callback ABI also matches getattrofunc. Use a heap type so the
   test can exercise the installed slot through ordinary Python lookup. */
PyObject *inspect_reader_type(int relay)
{
    PyType_Slot slots[] = {
        {Py_tp_getattro, relay ? (void *)client_relay : (void *)client_echo},
        {0, NULL}
    };
    PyType_Spec spec = {"snakeeyes.Reader", 0, 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots};
    return PyType_FromSpec(&spec);
}
