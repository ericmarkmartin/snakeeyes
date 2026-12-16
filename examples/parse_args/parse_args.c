#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic Py_BuildValue(PyObject *)
// snakeeyes-variadic Py_BuildValue(PyObject *, PyObject *)
// snakeeyes-variadic PyArg_Parse(PyObject **)
// snakeeyes-variadic PyArg_ParseTuple(PyObject **)
// snakeeyes-variadic PyArg_ParseTuple(PyObject **, PyObject **)
// snakeeyes-variadic PyArg_UnpackTuple(PyObject **, PyObject **)

int client_object(PyObject *args, const char *fmt, PyObject **out)
{
    return PyArg_Parse(args, fmt, out);
}

int client_tuple(PyObject *args, const char *fmt, PyObject **out)
{
    return PyArg_ParseTuple(args, fmt, out);
}

int client_pair(PyObject *args, const char *fmt, PyObject **first, PyObject **second)
{
    return PyArg_ParseTuple(args, fmt, first, second);
}

int client_tuple_v(PyObject *args, const char *fmt, va_list cursor)
{
    return PyArg_VaParse(args, fmt, cursor);
}

int client_unpack(PyObject *args, const char *name, Py_ssize_t min_count, Py_ssize_t max_count,
                  PyObject **first, PyObject **second)
{
    return PyArg_UnpackTuple(args, name, min_count, max_count, first, second);
}

PyObject *client_hold(PyObject *args, const char *fmt)
{
    PyObject *item;
    if (PyArg_ParseTuple(args, fmt, &item))
        return (Py_XNewRef)(item);
    return NULL;
}

/* With |O an omitted argument leaves item pointing at the input tuple.
   A supplied Python None overwrites it just like any other object. */
PyObject *client_optional_or_self(PyObject *args, const char *fmt)
{
    PyObject *item = args;
    if (PyArg_ParseTuple(args, fmt, &item))
        return (Py_XNewRef)(item);
    return NULL;
}

/* Restrict build_format to one object. The caller supplies a new
   reference for N, including when building the tuple itself fails. */
PyObject *client_build_and_hold(const char *build_format, PyObject *item, const char *parse_format)
{
    PyObject *temporary = Py_BuildValue(build_format, item);
    if (temporary) {
        PyObject *result = client_hold(temporary, parse_format);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}

/* A negative test for a caller expecting at most one positional
   argument. Each N consumes a separate reference to the same object. */
PyObject *client_build_pair_and_hold(const char *build_format, PyObject *item,
                                    const char *parse_format)
{
    PyObject *temporary = Py_BuildValue(build_format, item, item);
    if (temporary) {
        PyObject *result = client_optional_or_self(temporary, parse_format);
        Py_DecRef(temporary);
        return result;
    }
    return NULL;
}

/* Consumes args. The destinations are raw storage on return.
   No ownership of the borrowed elements is transferred. */
int client_read_and_drop(PyObject *args, const char *fmt,
                         PyObject **first, PyObject **second)
{
    int status = client_pair(args, fmt, first, second);
    Py_DecRef(args);
    return status;
}

/* Require a first O, a known nonempty tuple, or an initialized
   fallback in *first. A live fallback or supplied object is promoted
   before consuming args. An omitted NULL fallback returns NULL with
   no error, so check the exception indicator on a NULL result. */
PyObject *client_keep_first(PyObject *args, const char *fmt,
                            PyObject **first, PyObject **second)
{
    if (client_pair(args, fmt, first, second)) {
        PyObject *result = (Py_XNewRef)(*first);
        Py_DecRef(args);
        return result;
    }
    Py_DecRef(args);
    return NULL;
}

/* Install a borrowed fallback while args is still owned. A successful
   omission promotes it before client_keep_first releases the input. */
PyObject *client_keep_or_self(PyObject *args, const char *fmt,
                              PyObject **first, PyObject **second)
{
    *first = args;
    return client_keep_first(args, fmt, first, second);
}


/* With NULL in the optional first slot, classify the result into
   present, absent and failed. Consume both args and any new item. */
int client_first_status(PyObject *args, const char *fmt,
                        PyObject **first, PyObject **second)
{
    PyObject *item = client_keep_first(args, fmt, first, second);
    if (item) {
        Py_DecRef(item);
        return 1;
    }
    if (PyErr_Occurred())
        return -1;
    return 0;
}
