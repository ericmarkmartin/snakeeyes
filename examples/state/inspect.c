#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_get_handled(void);
PyObject *client_change_handled(PyObject *);
void client_set_handled(PyObject *);
void client_get_info(PyObject **, PyObject **, PyObject **);
void client_set_info(PyObject *, PyObject *, PyObject *);
void client_fetch(PyObject **, PyObject **, PyObject **);
void client_restore(PyObject *, PyObject *, PyObject *);
void client_roundtrip(void);

/* Exercise both the generated client and the three-argument wrappers.
   None here requests an initially clear indicator. */
int inspect_roundtrip(PyObject *exc)
{
    PyObject *type, *value, *trace;
    PyObject *expected = Py_IsNone(exc) ? NULL : exc;
    PyObject *expected_trace = expected ? PyException_GetTraceback(expected) : NULL;
    PyObject *handled = client_get_handled();
    PyErr_SetRaisedException(Py_XNewRef(expected));
    client_roundtrip();
    PyObject *during = client_get_handled();
    client_fetch(&type, &value, &trace);
    int ok = !PyErr_Occurred() && value == expected && trace == expected_trace &&
             type == (expected ? (PyObject *)Py_TYPE(expected) : NULL) && during == handled;
    client_restore(type, value, trace);
    PyObject *after = PyErr_GetRaisedException();
    ok = ok && after == expected;
    Py_DecRef(after);
    Py_DecRef(handled);
    Py_DecRef(during);
    Py_DecRef(expected_trace);
    return ok;
}

/* Keep the embedding Python frame's original handler intact. */
int inspect_handler(PyObject *replacement)
{
    PyObject *type, *value, *trace;
    PyObject *before = client_get_handled();
    client_get_info(&type, &value, &trace);
    PyObject *during = client_change_handled(replacement);
    client_set_info(type, value, trace);
    PyObject *after = client_get_handled();
    int ok = during == replacement && before == after && !PyErr_Occurred();
    Py_DecRef(before);
    Py_DecRef(during);
    Py_DecRef(after);
    return ok;
}

/* Called inside a generator whose own exception slot is empty. */
int inspect_inherited(void)
{
    PyObject *before = client_get_handled();
    client_set_handled(NULL);
    PyObject *after = client_change_handled(Py_None);
    int ok = before != NULL && before == after && !PyErr_Occurred();
    Py_DecRef(before);
    Py_DecRef(after);
    return ok;
}
