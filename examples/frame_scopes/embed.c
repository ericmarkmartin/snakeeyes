#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_builtins(void);
PyObject *client_globals(void);
PyObject *client_frame_builtins(void);
PyObject *client_frame_globals(void);
PyObject *client_hold_globals(void);
PyObject *client_locals(void);
PyObject *client_frame_locals(void);
PyFrameObject *client_frame(void);
PyCodeObject *client_current_code(void);

int main(void)
{
    Py_Initialize();
    if (client_frame() || client_current_code() || PyErr_Occurred())
        return 1;
    if (client_frame_globals() || client_globals() || client_hold_globals() || PyErr_Occurred())
        return 2;
    PyObject *builtins = client_frame_builtins();
    if (!builtins || builtins != client_builtins() || PyErr_Occurred())
        return 3;
    Py_DECREF(builtins);
    if (client_locals() || !PyErr_ExceptionMatches(PyExc_SystemError))
        return 4;
    PyErr_Clear();
    if (client_frame_locals() || !PyErr_ExceptionMatches(PyExc_SystemError))
        return 5;
    PyErr_Clear();
    return Py_FinalizeEx() < 0 ? 6 : 0;
}
