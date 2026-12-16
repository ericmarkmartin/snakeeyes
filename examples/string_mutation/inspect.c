/* Native test adapters for sole ownership and pending errors. */
#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_resize(PyObject **receiver, Py_ssize_t index);
int client_write(PyObject *receiver, Py_ssize_t index, Py_UCS4 ch);
void client_append(PyObject **receiver, PyObject *value);
void client_concat(PyObject **receiver, PyObject *value);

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
