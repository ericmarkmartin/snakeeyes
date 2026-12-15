#define Py_LIMITED_API 0x030D0000
#include <Python.h>

// snakeeyes-variadic Py_BuildValue(PyObject *, PyObject *) as objects
PyObject *client_objects(const char *fmt, PyObject *key, PyObject *value)
{
    return Py_BuildValue(fmt, key, value);
}

// snakeeyes-variadic Py_BuildValue(PyObject *, int, const char *, Py_ssize_t) as mixed
PyObject *client_mixed(const char *fmt, PyObject *item, int count,
                       const char *data, Py_ssize_t size)
{
    return Py_BuildValue(fmt, item, count, data, size);
}

typedef PyObject *(*builder)(void *);

// snakeeyes-variadic Py_BuildValue(builder, void *, builder, void *, builder, void *, builder, void *) as callbacks
PyObject *client_callbacks(const char *fmt, builder a, void *arg_a, builder b, void *arg_b,
                           builder c, void *arg_c, builder d, void *arg_d)
{
    return Py_BuildValue(fmt, a, arg_a, b, arg_b, c, arg_c, d, arg_d);
}

PyObject *client_vgroup(const char *fmt, va_list values)
{
    return Py_VaBuildValue(fmt, values);
}
