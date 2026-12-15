#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyGILState_STATE client_ensure(void)
{
    return PyGILState_Ensure();
}

void client_release(PyGILState_STATE state)
{
    PyGILState_Release(state);
}

PyThreadState *client_this_state(void)
{
    return PyGILState_GetThisThreadState();
}

/* The enclosing state can be attached, saved or absent. */
PyGILState_STATE client_balanced(void)
{
    PyGILState_STATE saved = PyGILState_Ensure();
    PyGILState_Release(saved);
    return saved;
}

/* Each Ensure has its own corresponding Release, even when the two
   return values have identical representations. */
PyGILState_STATE client_nested(void)
{
    PyGILState_STATE outer = PyGILState_Ensure();
    PyGILState_STATE inner = PyGILState_Ensure();
    PyGILState_Release(inner);
    PyGILState_Release(outer);
    return inner;
}
