#define Py_LIMITED_API 0x030D0000
#include <Python.h>

Py_UCS4 client_read(PyObject *receiver, Py_ssize_t index)
{
    return PyUnicode_ReadChar(receiver, index);
}

PyObject *client_ordinal(int value)
{
    return PyUnicode_FromOrdinal(value);
}

PyObject *client_substring(PyObject *obj, Py_ssize_t start, Py_ssize_t stop)
{
    return PyUnicode_Substring(obj, start, stop);
}

PyObject *client_concat(PyObject *receiver, PyObject *value)
{
    return PyUnicode_Concat(receiver, value);
}

PyObject *client_from_object(PyObject *receiver)
{
    return PyUnicode_FromObject(receiver);
}

int client_compare(PyObject *receiver, PyObject *value)
{
    return PyUnicode_Compare(receiver, value);
}

int client_contains(PyObject *receiver, PyObject *value)
{
    return PyUnicode_Contains(receiver, value);
}

int client_identifier(PyObject *receiver)
{
    return PyUnicode_IsIdentifier(receiver);
}

int client_compare_ascii(PyObject *receiver, const char *value)
{
    return PyUnicode_CompareWithASCIIString(receiver, value);
}

int client_equal_utf8(PyObject *receiver, const char *value)
{
    return PyUnicode_EqualToUTF8(receiver, value);
}

int client_equal_size(PyObject *obj, const char *str, Py_ssize_t size)
{
    return PyUnicode_EqualToUTF8AndSize(obj, str, size);
}

Py_ssize_t client_find(PyObject *obj, PyObject *sub, Py_ssize_t start, Py_ssize_t stop, int direction)
{
    return PyUnicode_Find(obj, sub, start, stop, direction);
}

Py_ssize_t client_find_char(PyObject *obj, Py_UCS4 sub, Py_ssize_t start, Py_ssize_t stop, int direction)
{
    return PyUnicode_FindChar(obj, sub, start, stop, direction);
}

Py_ssize_t client_tailmatch(PyObject *obj, PyObject *sub, Py_ssize_t start, Py_ssize_t stop, int direction)
{
    return PyUnicode_Tailmatch(obj, sub, start, stop, direction);
}

Py_ssize_t client_count(PyObject *obj, PyObject *sub, Py_ssize_t start, Py_ssize_t stop)
{
    return PyUnicode_Count(obj, sub, start, stop);
}

/* Keep one temporary in each frame so either failed constructor
   returns -1 with its exception and all acquired references released. */
static int same_ordinal(PyObject *decoded, int value)
{
    PyObject *ordinal = PyUnicode_FromOrdinal(value);
    if (ordinal) {
        int same = (Py_Is)(decoded, ordinal);
        Py_DecRef(ordinal);
        return same;
    }
    return -1;
}

/* The API permits distinct equal strings. CPython caches both for
   an ASCII byte, including the explicitly sized NUL. */
int client_ascii_identity(unsigned char value)
{
    PyObject *decoded = PyUnicode_DecodeUTF8((const char *)&value, 1L, NULL);
    if (decoded) {
        int same = same_ordinal(decoded, value);
        Py_DecRef(decoded);
        return same;
    }
    return -1;
}
