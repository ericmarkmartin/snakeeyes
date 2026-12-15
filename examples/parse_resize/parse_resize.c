#define Py_LIMITED_API 0x030D0000
#include <Python.h>
// snakeeyes-variadic PyArg_ParseTuple(char **)

/* target is a bytearray. A normal test passes it as args[0] too.
   The y* branch retrieves a char ** before converting it to Py_buffer *. */
int client_resize_pinned(PyObject *args, const char *fmt, PyObject *target)
{
    Py_buffer view;
    int status;
    if (PyArg_ParseTuple(args, fmt, (char **)&view)) {
        status = PyByteArray_Resize(target, 0L);
        PyBuffer_Release(&view);
        return status;
    }
    return -1;
}
