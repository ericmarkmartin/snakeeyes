#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_set(unsigned long, PyObject *);
int client_cancel(unsigned long);
int client_replace_and_cancel(unsigned long, PyObject *);

/* Only target this thread, and cancel before giving control back to
   Python. The caller supplies ordinary exception classes. */
int inspect_slots(PyObject *first, PyObject *second, PyObject *pending)
{
    unsigned long key = PyThread_get_thread_ident();
    Py_ssize_t a = Py_REFCNT(first);
    Py_ssize_t b = Py_REFCNT(second);
    PyErr_SetRaisedException(Py_NewRef(pending));
    int hit = client_set(key, first);
    int first_owned = Py_REFCNT(first) == a + 1;
    int same = client_set(key, first);
    int same_owned = Py_REFCNT(first) == a + 1;
    int replaced = client_set(key, second);
    int replaced_owned = Py_REFCNT(first) == a && Py_REFCNT(second) == b + 1;
    int cleared = client_cancel(key);
    int released = Py_REFCNT(first) == a && Py_REFCNT(second) == b;
    int pair = client_replace_and_cancel(key, second);
    PyObject *restored = PyErr_GetRaisedException();
    int ok = hit == 1 && first_owned && same == 1 && same_owned &&
             replaced == 1 && replaced_owned && cleared == 1 && released &&
             pair == 1 && Py_REFCNT(second) == b && restored == pending;
    Py_XDECREF(restored);
    return ok;
}
