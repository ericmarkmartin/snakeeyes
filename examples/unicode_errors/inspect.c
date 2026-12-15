#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_decode_roundtrip(PyObject *, Py_ssize_t, Py_ssize_t *);
int client_encode_roundtrip(PyObject *, Py_ssize_t, Py_ssize_t *);

/* Set succeeds on ill-typed inputs. The subsequent Get fails without
   overwriting the caller's position slot. */
int inspect_bad_input(PyObject *exc, int decode)
{
    Py_ssize_t slot = 77;
    int status = decode ? client_decode_roundtrip(exc, -42, &slot)
                        : client_encode_roundtrip(exc, -42, &slot);
    int ok = status == -1 && slot == 77 && PyErr_Occurred() &&
             PyErr_ExceptionMatches(PyExc_TypeError);
    PyErr_Clear();
    return ok;
}
