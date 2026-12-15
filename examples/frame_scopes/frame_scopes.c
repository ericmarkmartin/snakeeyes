#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_builtins(void)
{
    return PyEval_GetBuiltins();
}

PyObject *client_frame_builtins(void)
{
    return PyEval_GetFrameBuiltins();
}

PyObject *client_globals(void)
{
    return PyEval_GetGlobals();
}

PyObject *client_frame_globals(void)
{
    return PyEval_GetFrameGlobals();
}

PyObject *client_locals(void)
{
    return PyEval_GetLocals();
}

PyObject *client_frame_locals(void)
{
    return PyEval_GetFrameLocals();
}

PyFrameObject *client_frame(void)
{
    return PyEval_GetFrame();
}

PyObject *client_hold_globals(void)
{
    return (Py_XNewRef)(PyEval_GetGlobals());
}

PyCodeObject *client_current_code(void)
{
    PyFrameObject *frame = PyEval_GetFrame();
    if (frame)
        return PyFrame_GetCode(frame);
    return NULL;
}
