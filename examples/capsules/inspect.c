#define Py_LIMITED_API 0x030D0000
#include <Python.h>

static int first_calls;
static int second_calls;
static void *saved_context;

static void first(PyObject *capsule)
{
    ++first_calls;
    saved_context = PyCapsule_GetContext(capsule);
}

static void second(PyObject *capsule)
{
    ++second_calls;
    saved_context = PyCapsule_GetContext(capsule);
    /* Changing the field in the callback must not run another destructor. */
    if (PyCapsule_SetDestructor(capsule, first) < 0) {
        PyErr_WriteUnraisable(capsule);
    }
}

PyCapsule_Destructor inspect_destructor(int index)
{
    return index == 0 ? first : second;
}

int inspect_count(int index)
{
    return index == 0 ? first_calls : second_calls;
}

void *inspect_context(void)
{
    return saved_context;
}

int client_capsule_valid(PyObject *, const char *);

int inspect_valid_error(PyObject *x, const char *name, PyObject *exc)
{
    PyErr_SetRaisedException(Py_NewRef(exc));
    int status = client_capsule_valid(x, name);
    PyObject *after = PyErr_GetRaisedException();
    int ok = exc == after;
    Py_DecRef(after);
    return ok ? status : -1;
}
