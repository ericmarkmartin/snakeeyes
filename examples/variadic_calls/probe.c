/* The method can fail before va_start. Check ownership independently
   of the Python exception class on each side of that decision. */
#include <Python.h>

extern PyObject *client_named(PyObject *, const char *, const char *, PyObject *);
extern PyObject *client_format(PyObject *, const char *, PyObject *);

static int check(PyObject *obj, const char *name, PyObject *error, int read)
{
    PyObject *x = PyList_New(0);
    if (!x)
        return 0;
    Py_ssize_t initial = Py_REFCNT(x);
    PyObject *result = name ? client_named(obj, name, "N", Py_NewRef(x))
                            : client_format(obj, "N", Py_NewRef(x));
    Py_ssize_t extra = Py_REFCNT(x) - initial;
    int status = error ? result == NULL && PyErr_ExceptionMatches(error)
                       : result != NULL && !PyErr_Occurred();
    PyErr_Clear();
    Py_XDECREF(result);
    if (extra == 1)
        Py_DecRef(x);
    Py_DecRef(x);
    return status && extra == !read;
}

int main(void)
{
    Py_Initialize();
    PyObject *obj = PyList_New(0);
    int ok = obj && check(obj, "missing", PyExc_AttributeError, 0)
                 && check(obj, "__doc__", PyExc_TypeError, 0)
                 && check(obj, "count", NULL, 1)
                 && check(obj, "index", PyExc_ValueError, 1)
                 && check(obj, NULL, PyExc_TypeError, 1);
    Py_XDECREF(obj);
    return Py_FinalizeEx() < 0 ? 2 : !ok;
}
