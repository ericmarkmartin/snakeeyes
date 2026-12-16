#define Py_LIMITED_API 0x030D0000
#include <Python.h>

Py_ssize_t client_length(PyObject *receiver)
{
    return PyObject_Size(receiver);
}

static Py_ssize_t box_length(PyObject *self)
{
    return 7;
}

PyObject *make_box_type(void)
{
    static PyType_Slot slots[] = {
        {Py_sq_length, NULL},
        {0, NULL}
    };
    static PyType_Spec spec = {
        .name = "snakeeyes.Box",
        .flags = Py_TPFLAGS_DEFAULT,
        .slots = slots
    };
    slots[0].pfunc = (void *)box_length;
    return PyType_FromSpec(&spec);
}

Py_ssize_t client_length_alias(PyObject *receiver)
{
    return PyObject_Length(receiver);
}

Py_ssize_t client_list_size(PyObject *receiver)
{
    return PyList_Size(receiver);
}

Py_ssize_t client_tuple_size(PyObject *receiver)
{
    return PyTuple_Size(receiver);
}

Py_ssize_t client_bytes_size(PyObject *receiver)
{
    return PyBytes_Size(receiver);
}

Py_ssize_t client_unicode_size(PyObject *receiver)
{
    return PyUnicode_GetLength(receiver);
}

Py_ssize_t client_dict_size(PyObject *receiver)
{
    return PyDict_Size(receiver);
}

Py_ssize_t client_set_size(PyObject *receiver)
{
    return PySet_Size(receiver);
}

Py_ssize_t client_bytearray_size(PyObject *receiver)
{
    return PyByteArray_Size(receiver);
}

Py_ssize_t client_sequence_size(PyObject *receiver)
{
    return PySequence_Size(receiver);
}

Py_ssize_t client_sequence_length(PyObject *receiver)
{
    return PySequence_Length(receiver);
}

Py_ssize_t client_mapping_size(PyObject *receiver)
{
    return PyMapping_Size(receiver);
}

Py_ssize_t client_mapping_length(PyObject *receiver)
{
    return PyMapping_Length(receiver);
}

/* A subclass hook can resize the list during PyObject_Size. */
Py_ssize_t client_list_size_after_len(PyObject *receiver)
{
    if (PyObject_Size(receiver) < 0) {
        return -1;
    }
    return PyList_Size(receiver);
}

/* The two arguments alias. A failed append skips the length call. */
Py_ssize_t client_append_length(PyObject *receiver)
{
    if (PyList_Append(receiver, receiver) < 0) {
        return -1;
    }
    return PyObject_Size(receiver);
}

/* A sq_length slot for a list subclass. The resize can fail before
   the method returns its own length. */
Py_ssize_t client_append_box_length(PyObject *receiver)
{
    if (PyList_Append(receiver, receiver) < 0) {
        return -1;
    }
    return 7;
}

/* Borrow the third element after an overloadable length operation.
   A failing length must keep its exception and skip the read. */
PyObject *client_item_after_len(PyObject *receiver)
{
    if (PyObject_Size(receiver) < 0) {
        return NULL;
    }
    return PyList_GetItem(receiver, 2);
}

/* The status from PyList_Append is also a legal nb_bool result.
   Zero means false after the mutation and -1 propagates an error. */
int client_append_box_truth(PyObject *receiver)
{
    return PyList_Append(receiver, receiver);
}

/* Truth can use a different effective method from PyObject_Size.
   Return zero or the pending error immediately. */
Py_ssize_t client_guarded_length(PyObject *receiver)
{
    int status = PyObject_IsTrue(receiver);
    if (status < 1) {
        return status;
    }
    return PyObject_Size(receiver);
}

/* Both inputs are borrowed. The selected operand escapes as an
   owned reference. A raised test publishes neither operand. */
PyObject *client_object_or(PyObject *x, PyObject *y)
{
    int truth = PyObject_IsTrue(x);
    if (truth < 0) {
        return NULL;
    }
    if (truth == 0) {
        return (Py_NewRef)(y);
    }
    return (Py_NewRef)(x);
}

PyObject *client_object_and(PyObject *x, PyObject *y)
{
    int truth = PyObject_IsTrue(x);
    if (truth < 0) {
        return NULL;
    }
    if (truth == 0) {
        return (Py_NewRef)(x);
    }
    return (Py_NewRef)(y);
}
