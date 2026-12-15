#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_add_ref(PyObject *, const char *, PyObject *);
int client_add_object(PyObject *, const char *, PyObject *);
int client_add(PyObject *, const char *, PyObject *);
int client_add_owned(PyObject *, const char *, PyObject *);

typedef int (*add_fn)(PyObject *, const char *, PyObject *);
static add_fn adders[] = {client_add_ref, client_add_object, client_add, client_add_owned};

/* Supply exactly the reference expected by each API, reclaiming only
   the one returned on failure by the legacy operation. */
int inspect_add(int mode, PyObject *module, const char *key, PyObject *value)
{
    if (mode < 0 || mode >= 4) {
        return PyErr_BadArgument();
    }
    if (mode != 0) {
        Py_IncRef(value);
    }
    int status = adders[mode](module, key, value);
    if (mode == 1 && status != 0) {
        Py_DecRef(value);
    }
    return status;
}

int inspect_null(PyObject *module, PyObject *pending)
{
    for (int i = 0; i < 4; ++i) {
        PyErr_SetRaisedException(Py_NewRef(pending));
        int status = adders[i](module, "absent", NULL);
        PyObject *after = PyErr_GetRaisedException();
        int ok = status == -1 && after == pending;
        Py_DecRef(after);
        if (!ok) {
            return 0;
        }
    }
    return 1;
}
