#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTupleAndKeywords(PyObject **, PyObject **)
// snakeeyes-variadic PyArg_ParseTupleAndKeywords(PyObject **, PyObject **, PyObject **)

int client_pair(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                PyObject **first, PyObject **second)
{
    return PyArg_ParseTupleAndKeywords(args, kwargs, fmt, names, first, second);
}

int client_triple(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                  PyObject **first, PyObject **second, PyObject **third)
{
    return PyArg_ParseTupleAndKeywords(args, kwargs, fmt, names, first, second, third);
}

int client_keywords_v(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                      va_list cursor)
{
    return PyArg_VaParseTupleAndKeywords(args, kwargs, fmt, names, cursor);
}

/* Caller contract: the second argument is required, and its owner
   keeps it live at the same address across subsequent comparisons. */
PyObject *client_keyword_ref(PyObject *args, PyObject *kwargs, const char *fmt, char *const *names,
                             PyObject **first, PyObject **second, PyObject **third)
{
    if (PyArg_ParseTupleAndKeywords(args, kwargs, fmt, names, first, second, third))
        return (Py_XNewRef)(*second);
    return NULL;
}
