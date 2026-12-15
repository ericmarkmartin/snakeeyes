#define Py_LIMITED_API 0x030D0000
#include <Python.h>

void client_init_threads(void)
{
    PyEval_InitThreads();
}

PyThreadState *client_save(void)
{
    return PyEval_SaveThread();
}

void client_restore(PyThreadState *receiver)
{
    PyEval_RestoreThread(receiver);
}

void client_acquire(PyThreadState *receiver)
{
    PyEval_AcquireThread(receiver);
}

void client_release(PyThreadState *receiver)
{
    PyEval_ReleaseThread(receiver);
}

PyThreadState *client_thread(void)
{
    return PyThreadState_Get();
}

PyInterpreterState *client_interpreter(void)
{
    return PyInterpreterState_Get();
}

PyThreadState *client_swap(PyThreadState *receiver)
{
    return PyThreadState_Swap(receiver);
}

PyInterpreterState *client_owner(PyThreadState *receiver)
{
    return PyThreadState_GetInterpreter(receiver);
}

uint64_t client_thread_id(PyThreadState *receiver)
{
    return PyThreadState_GetID(receiver);
}

int64_t client_interpreter_id(PyInterpreterState *receiver)
{
    return PyInterpreterState_GetID(receiver);
}

PyThreadState *client_allow(void)
{
    Py_BEGIN_ALLOW_THREADS
    Py_END_ALLOW_THREADS
    return PyThreadState_Get();
}

uint64_t client_current_id(void)
{
    return PyThreadState_GetID(PyThreadState_Get());
}
