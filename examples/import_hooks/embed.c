#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_import(PyObject *receiver);
PyObject *client_import_bytes(const char *receiver);

int main(void)
{
    Py_Initialize();
    if (PyEval_GetGlobals() || PyErr_Occurred())
        return 1;
    PyObject *key = PyUnicode_FromString("sys");
    if (!key)
        return 2;
    PyObject *sys = client_import(key);
    PyObject *again = client_import_bytes("sys");
    if (!sys || again != sys || PyErr_Occurred())
        return 3;
    Py_DECREF(key);
    Py_DECREF(sys);
    Py_DECREF(again);
    return Py_FinalizeEx() < 0 ? 4 : 0;
}
