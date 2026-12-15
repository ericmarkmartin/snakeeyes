/* Native-only adapter to enter PyFile_WriteString with a pending error. */
#define Py_LIMITED_API 0x030D0000
#include <Python.h>

int client_text(const char *data, PyObject *file);

int test_pending(PyObject *file)
{
    PyErr_SetString(PyExc_ValueError, "original error");
    int status = client_text("unwritten", file);
    if (!PyErr_ExceptionMatches(PyExc_ValueError))
        return 99;
    PyErr_Clear();
    return status;
}
