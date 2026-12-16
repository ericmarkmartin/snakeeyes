#define Py_LIMITED_API 0x030D0000
#include <Python.h>

// snakeeyes-variadic PyUnicode_FromFormat() as literal
PyObject *client_literal(const char *fmt)
{
    return PyUnicode_FromFormat(fmt);
}

// snakeeyes-variadic PyUnicode_FromFormat(PyObject *) as one
PyObject *client_one(const char *fmt, PyObject *item)
{
    return PyUnicode_FromFormat(fmt, item);
}

// snakeeyes-variadic PyUnicode_FromFormat(PyObject *, PyObject *) as pair
PyObject *client_pair(const char *fmt, PyObject *first, PyObject *second)
{
    return PyUnicode_FromFormat(fmt, first, second);
}

// snakeeyes-variadic PyUnicode_FromFormat(int, int, PyObject *) as width
PyObject *client_width(const char *fmt, int width, int precision, PyObject *item)
{
    return PyUnicode_FromFormat(fmt, width, precision, item);
}

// snakeeyes-variadic PyUnicode_FromFormat(int, int, const char *) as narrow
PyObject *client_narrow(const char *fmt, int width, int precision, const char *data)
{
    return PyUnicode_FromFormat(fmt, width, precision, data);
}

// snakeeyes-variadic PyUnicode_FromFormat(int, int, const wchar_t *) as wide
PyObject *client_wide(const char *fmt, int width, int precision, const wchar_t *data)
{
    return PyUnicode_FromFormat(fmt, width, precision, data);
}

// snakeeyes-variadic PyUnicode_FromFormat(PyObject *, const char *) as fallback
PyObject *client_fallback(const char *fmt, PyObject *item, const char *fallback)
{
    return PyUnicode_FromFormat(fmt, item, fallback);
}

// snakeeyes-variadic PyUnicode_FromFormat(PyObject *, const wchar_t *) as wide_fallback
PyObject *client_wide_fallback(const char *fmt, PyObject *item, const wchar_t *fallback)
{
    return PyUnicode_FromFormat(fmt, item, fallback);
}

// snakeeyes-variadic PyUnicode_FromFormat(Py_ssize_t, size_t, unsigned int, int) as numbers
PyObject *client_numbers(const char *fmt, Py_ssize_t index, size_t count, unsigned int bits, int code)
{
    return PyUnicode_FromFormat(fmt, index, count, bits, code);
}

// snakeeyes-variadic PyUnicode_FromFormat(long long, unsigned long long) as wide_numbers
PyObject *client_wide_numbers(const char *fmt, long long value, unsigned long long bits)
{
    return PyUnicode_FromFormat(fmt, value, bits);
}

// snakeeyes-variadic PyUnicode_FromFormat(int) as character
PyObject *client_character(const char *fmt, int ordinal)
{
    return PyUnicode_FromFormat(fmt, ordinal);
}

// snakeeyes-variadic PyUnicode_FromFormat(void *) as address
PyObject *client_address(const char *fmt, void *pointer)
{
    return PyUnicode_FromFormat(fmt, pointer);
}

// snakeeyes-variadic PyUnicode_FromFormat(PyObject *, const char *, PyObject *, Py_ssize_t) as mixed
PyObject *client_mixed(const char *fmt, PyObject *first, const char *data, PyObject *second, Py_ssize_t index)
{
    return PyUnicode_FromFormat(fmt, first, data, second, index);
}

PyObject *client_v(const char *fmt, va_list args)
{
    return PyUnicode_FromFormatV(fmt, args);
}

/* PyUnicode_FromFormatV traverses a private copy. If formatting raised,
   discard that exception and try again on the original cursor. */
PyObject *client_retry(const char *fmt, va_list args)
{
    PyObject *value = PyUnicode_FromFormatV(fmt, args);
    if (value) {
        return value;
    }
    PyErr_Clear();
    return PyUnicode_FromFormatV(fmt, args);
}
