#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_call_guard(const char *);
int client_enter(const char *);
void client_leave(void);
int client_repr_enter(PyObject *);
void client_repr_leave(PyObject *);

/* Exercise logical recursion from one C frame. Balance every success
   while the failure's exception is pending. */
int guard_budget(void)
{
    int entered = 0;
    int result = -1;
    while (entered < 100000) {
        if (client_call_guard(" in guard probe")) {
            if (PyErr_ExceptionMatches(PyExc_RecursionError)) {
                result = entered;
            }
            break;
        }
        if (client_enter(" in depth probe")) {
            break;
        }
        entered++;
    }
    while (entered > 0) {
        client_leave();
        entered--;
    }
    if (result >= 0 && PyErr_ExceptionMatches(PyExc_RecursionError)) {
        PyErr_Clear();
        return result;
    }
    return -1;
}

int repr_preserves(PyObject *receiver, PyObject *error)
{
    if (client_repr_enter(receiver) != 0) {
        return 0;
    }
    PyErr_SetRaisedException(Py_NewRef(error));
    client_repr_leave(receiver);
    PyObject *observed = PyErr_GetRaisedException();
    int same = observed == error;
    Py_XDECREF(observed);
    return same;
}
