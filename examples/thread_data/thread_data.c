#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_thread_dict(void)
{
    return PyThreadState_GetDict();
}

PyObject *client_interpreter_dict(PyInterpreterState *receiver)
{
    return PyInterpreterState_GetDict(receiver);
}

PyFrameObject *client_frame(PyThreadState *receiver)
{
    return PyThreadState_GetFrame(receiver);
}

PyFrameObject *client_current_frame(void)
{
    return PyThreadState_GetFrame(PyThreadState_Get());
}

PyObject *client_keep_dict(void)
{
    return (Py_XNewRef)(PyThreadState_GetDict());
}
