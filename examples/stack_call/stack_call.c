#define Py_LIMITED_API 0x030D0000
#include <Python.h>

// snakeeyes-variadic PyObject_CallFunction(PyObject *, int, const char *, Py_ssize_t) as mixed
PyObject *client_mixed(PyObject *target, const char *fmt, PyObject *item, int number,
                       const char *data, Py_ssize_t size)
{
    return PyObject_CallFunction(target, fmt, item, number, data, size);
}

// snakeeyes-variadic PyObject_CallMethod(PyObject *, int, const char *, Py_ssize_t) as mixed
PyObject *client_named(PyObject *target, const char *name, const char *fmt, PyObject *item,
                       int number, const char *data, Py_ssize_t size)
{
    return PyObject_CallMethod(target, name, fmt, item, number, data, size);
}

// snakeeyes-variadic PyObject_CallFunction(PyObject *, PyObject *, PyObject *, PyObject *, PyObject *, PyObject *) as six
PyObject *client_six(PyObject *target, const char *fmt, PyObject *a, PyObject *b,
                     PyObject *c, PyObject *d, PyObject *e, PyObject *f)
{
    return PyObject_CallFunction(target, fmt, a, b, c, d, e, f);
}

typedef PyObject *(*builder)(void *);

// snakeeyes-variadic PyObject_CallFunction(builder, void *, builder, void *, builder, void *, builder, void *) as steps
PyObject *client_steps(PyObject *target, const char *fmt, builder a, void *arg_a,
                       builder b, void *arg_b, builder c, void *arg_c, builder d, void *arg_d)
{
    return PyObject_CallFunction(target, fmt, a, arg_a, b, arg_b, c, arg_c, d, arg_d);
}

// snakeeyes-variadic PyObject_CallMethod(builder, void *, builder, void *, builder, void *, builder, void *) as steps
PyObject *client_method_steps(PyObject *target, const char *name, const char *fmt,
                              builder a, void *arg_a, builder b, void *arg_b,
                              builder c, void *arg_c, builder d, void *arg_d)
{
    return PyObject_CallMethod(target, name, fmt, a, arg_a, b, arg_b, c, arg_c, d, arg_d);
}
