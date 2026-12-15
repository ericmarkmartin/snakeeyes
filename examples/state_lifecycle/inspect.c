#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyThreadState *client_new_thread(PyInterpreterState *);
void client_clear_thread(PyThreadState *);
void client_delete_thread(PyThreadState *);

static _Thread_local PyThreadState *expected;
static _Thread_local int cleared;

static void on_clear(PyObject *capsule)
{
    (void)capsule;
    cleared = PyThreadState_Get() == expected;
}

/* Prepare a thread dictionary with a finalizer. Clear the spare only
   after the original state is current again. */
int check_cleanup(void)
{
    PyInterpreterState *interp = PyInterpreterState_Get();
    expected = PyThreadState_Get();
    PyThreadState *spare = client_new_thread(interp);
    if (spare == NULL) {
        return 0;
    }
    int separate = spare != expected && PyThreadState_Get() == expected &&
                   PyThreadState_GetInterpreter(spare) == interp &&
                   PyThreadState_GetID(spare) != PyThreadState_GetID(expected);
    PyThreadState *original = PyThreadState_Swap(spare);
    PyObject *dict = PyThreadState_GetDict();
    PyObject *capsule = PyCapsule_New(&cleared, NULL, on_clear);
    int installed = dict && capsule && PyDict_SetItemString(dict, "probe", capsule) == 0;
    Py_XDECREF(capsule);
    if (!installed) {
        PyErr_Clear();
    }
    PyThreadState *returned = PyThreadState_Swap(original);
    int restored = original == expected && returned == spare;
    cleared = 0;
    client_clear_thread(spare);
    int observed = cleared;
    client_delete_thread(spare);
    return separate && restored &&
           installed && observed && PyThreadState_Get() == expected;
}
