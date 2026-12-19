#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_eval(PyObject *code, PyObject *globals, PyObject *locals)
{
    return PyEval_EvalCode(code, globals, locals);
}

PyObject *client_extended(PyObject *code, PyObject *globals, PyObject *locals,
                          PyObject *const *args, int nargs,
                          PyObject *const *kws, int nkws,
                          PyObject *const *defs, int ndefs,
                          PyObject *kwdefs, PyObject *closure)
{
    return PyEval_EvalCodeEx(code, globals, locals, args, nargs, kws, nkws,
                             defs, ndefs, kwdefs, closure);
}

PyObject *client_frame(PyFrameObject *frame)
{
    return PyEval_EvalFrame(frame);
}

PyObject *client_frame_ex(PyFrameObject *frame, int flag)
{
    return PyEval_EvalFrameEx(frame, flag);
}

PyObject *client_resume(PyFrameObject *receiver)
{
    return PyEval_EvalFrameEx(receiver, 0);
}

PyObject *client_in_globals(PyObject *receiver, PyObject *value)
{
    return PyEval_EvalCode(receiver, value, NULL);
}

PyObject *client_capture(PyObject *code, PyObject *globals)
{
    PyObject *result = PyEval_EvalCode(code, globals, NULL);
    if (result)
        return result;
    return PyErr_GetRaisedException();
}

/* Preserve evaluator exceptions and report the allocation miss which
   otherwise returns NULL with no exception on the pinned runtime. */
PyObject *client_checked_extended(
    PyObject *code, PyObject *globals, PyObject *locals,
    PyObject *const *args, int nargs, PyObject *const *kws, int nkws,
    PyObject *const *defs, int ndefs, PyObject *kwdefs, PyObject *closure)
{
    PyObject *result = PyEval_EvalCodeEx(code, globals, locals, args, nargs, kws,
                                         nkws, defs, ndefs, kwdefs, closure);
    if (result)
        return result;
    if (PyErr_Occurred())
        return result;
    return PyErr_NoMemory();
}
