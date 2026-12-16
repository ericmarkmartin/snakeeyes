#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_append(PyObject **receiver, PyObject *value)
{
    PyUnicode_Append(receiver, value);
}

void client_append_del(PyObject **receiver, PyObject *value)
{
    PyUnicode_AppendAndDel(receiver, value);
}

void client_concat(PyObject **receiver, PyObject *value)
{
    PyBytes_Concat(receiver, value);
}

void client_concat_del(PyObject **receiver, PyObject *value)
{
    PyBytes_ConcatAndDel(receiver, value);
}

void client_append_copy(PyObject **receiver, PyObject *value)
{
    PyUnicode_AppendAndDel(receiver, (Py_NewRef)(value));
}

void client_intern(PyObject **receiver)
{
    PyUnicode_InternInPlace(receiver);
}

int client_resize(PyObject **receiver, Py_ssize_t index)
{
    return PyUnicode_Resize(receiver, index);
}

int client_write(PyObject *receiver, Py_ssize_t index, Py_UCS4 ch)
{
    return PyUnicode_WriteChar(receiver, index, ch);
}

PyObject *client_array_concat(PyObject *receiver, PyObject *value)
{
    return PyByteArray_Concat(receiver, value);
}

int client_array_resize(PyObject *receiver, Py_ssize_t index)
{
    return PyByteArray_Resize(receiver, index);
}

Py_UCS4 client_fill_read(PyObject *receiver, Py_ssize_t count,
                         Py_ssize_t index, Py_UCS4 ch)
{
    Py_ssize_t i = 0L;
    while (i < count) {
        if (PyUnicode_WriteChar(receiver, i, ch))
            return 4294967295U;
        i = i + 1L;
    }
    return PyUnicode_ReadChar(receiver, index);
}

/* A synchronous proxy for a live, nonempty bytearray. It can rewrite
   storage already exported by the other operand. */
struct forwarding_buffer {
    PyObject_HEAD
    PyObject *target;
};

int client_rewrite_buffer(PyObject *receiver, Py_buffer *view, int flags)
{
    PyObject *target = ((struct forwarding_buffer *)receiver)->target;
    *(unsigned char *)PyByteArray_AsString(target) = 65;
    return PyObject_GetBuffer(target, view, flags);
}

/* Keep the earlier snapshot across the next exporter's callback. */
PyObject *client_array_history(PyObject *receiver, PyObject *value)
{
    PyObject *saved = PyByteArray_Concat(receiver, receiver);
    if (saved) {
        PyObject *next = PyByteArray_Concat(receiver, value);
        if (next) {
            Py_DecRef(next);
            return saved;
        }
        Py_DecRef(saved);
    }
    return NULL;
}
