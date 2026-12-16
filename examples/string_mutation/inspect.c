/* Native test adapters for sole ownership and pending errors. */
#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_resize(PyObject **receiver, Py_ssize_t index);
int client_write(PyObject *receiver, Py_ssize_t index, Py_UCS4 ch);
void client_append(PyObject **receiver, PyObject *value);
void client_concat(PyObject **receiver, PyObject *value);
void client_concat_del(PyObject **receiver, PyObject *value);

PyObject *test_grow(Py_UCS4 ch)
{
    PyObject *s = PyUnicode_FromStringAndSize("ab", 2);
    if (!s)
        return NULL;
    if (client_resize(&s, 3) < 0 || client_write(s, 2, ch) < 0) {
        Py_DecRef(s);
        return NULL;
    }
    return s;
}

PyObject *test_unique_concat(PyObject *value)
{
    PyObject *s = PyBytes_FromStringAndSize("ab", 2);
    if (s)
        client_concat(&s, value);
    return s;
}

PyObject *test_unique_concat_del(PyObject *value)
{
    static const char prefix[] = "fresh\0lhs";
    PyObject *s = PyBytes_FromStringAndSize(prefix, sizeof prefix - 1);
    if (s)
        client_concat_del(&s, (Py_NewRef)(value));
    return s;
}

void test_pending(PyObject **receiver, int unicode)
{
    PyErr_SetString(PyExc_ValueError, "earlier error");
    if (unicode)
        client_append(receiver, NULL);
    else
        client_concat(receiver, NULL);
}

Py_UCS4 client_fill_read(PyObject *receiver, Py_ssize_t count,
                         Py_ssize_t index, Py_UCS4 ch);

PyObject *test_fill(const char *seed, Py_ssize_t count,
                    Py_ssize_t index, Py_UCS4 ch, Py_UCS4 *result)
{
    PyObject *s = PyUnicode_FromString(seed);
    if (!s)
        return NULL;
    *result = client_fill_read(s, count, index, ch);
    if (*result == 4294967295U) {
        Py_DecRef(s);
        return NULL;
    }
    return s;
}

/* Construct a proxy for this call only. Its target is borrowed from the
   caller and cleared before the instance is released. */
#include <stddef.h>
struct forwarding_buffer {
    PyObject_HEAD
    PyObject *target;
};

_Static_assert(offsetof(struct forwarding_buffer, target) == 16 &&
               sizeof(struct forwarding_buffer) == 24, "forwarding_buffer");

PyObject *client_array_concat(PyObject *, PyObject *);
PyObject *client_array_history(PyObject *, PyObject *);
int client_rewrite_buffer(PyObject *, Py_buffer *, int);

static PyObject *inspect_forward(PyObject *left, PyObject *proxy)
{
    Py_buffer a, b;
    if (PyObject_GetBuffer(left, &a, PyBUF_SIMPLE))
        return NULL;
    if (PyObject_GetBuffer(proxy, &b, PyBUF_SIMPLE)) {
        PyBuffer_Release(&a);
        return NULL;
    }
    int same = a.obj == left && b.obj == left && a.buf == b.buf &&
               a.len == b.len && a.len > 0 && *(unsigned char *)a.buf == 65;
    PyBuffer_Release(&a);
    PyBuffer_Release(&b);
    if (!same) {
        PyErr_SetString(PyExc_AssertionError, "second view must alias the first");
        return NULL;
    }
    return (Py_NewRef)(left);
}

PyObject *test_array_rewrite(PyObject *left, int mode)
{
    PyType_Slot slots[] = {
        {Py_bf_getbuffer, client_rewrite_buffer},
        {0, NULL}
    };
    PyType_Spec spec = {
        "snakeeyes.ForwardingBuffer", sizeof(struct forwarding_buffer), 0,
        Py_TPFLAGS_DEFAULT | Py_TPFLAGS_DISALLOW_INSTANTIATION, slots
    };
    PyObject *type = PyType_FromSpec(&spec);
    if (!type)
        return NULL;
    PyObject *proxy = PyType_GenericAlloc((PyTypeObject *)type, 0);
    Py_DecRef(type);
    if (!proxy)
        return NULL;

    PyObject *result = NULL;
    if (!Py_IS_TYPE(left, &PyByteArray_Type) || PyByteArray_Size(left) <= 0) {
        PyErr_SetString(PyExc_ValueError, "expected a nonempty exact bytearray");
    } else {
        ((struct forwarding_buffer *)proxy)->target = left;
        if (mode == -1)
            result = inspect_forward(left, proxy);
        else if (mode == -2)
            result = client_array_history(left, proxy);
        else
            result = client_array_concat(mode & 1 ? proxy : left, mode & 2 ? proxy : left);
        ((struct forwarding_buffer *)proxy)->target = NULL;
    }
    Py_DecRef(proxy);
    return result;
}
