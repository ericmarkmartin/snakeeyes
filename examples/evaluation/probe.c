/* Optional CPython-only regression probe. This test harness uses full
   headers for runtime hooks. evaluation.c stays a Limited API client. */
#include <Python.h>
#include <frameobject.h>

PyObject *client_extended(PyObject *, PyObject *, PyObject *,
                          PyObject *const *, int, PyObject *const *, int,
                          PyObject *const *, int, PyObject *, PyObject *);
PyObject *client_checked_extended(PyObject *, PyObject *, PyObject *,
                                  PyObject *const *, int, PyObject *const *, int,
                                  PyObject *const *, int, PyObject *, PyObject *);
PyObject *client_frame(PyFrameObject *);
PyObject *client_frame_ex(PyFrameObject *, int);
PyObject *client_resume(PyFrameObject *);

static PyMemAllocatorEx previous;
static int refused;

static void *fail_vector(void *ctx, size_t size)
{
    if (!refused && size == sizeof(PyObject *)) {
        refused = 1;
        return NULL;
    }
    return previous.malloc(ctx, size);
}

static int observed;
static struct _PyInterpreterFrame *seen;

/* Only observe dispatch. No bytecode is executed on this frame. */
static PyObject *observe_frame(PyThreadState *tstate, struct _PyInterpreterFrame *f,
                               int flag)
{
    (void)tstate;
    observed = flag;
    seen = f;
    return flag ? PyErr_GetRaisedException() : Py_NewRef(Py_None);
}

/* A probe borrows the class. Taking the instance clears the
   indicator and produces the single reference released here. */
static int capture_once(PyObject *expected)
{
    if (PyErr_Occurred() != expected)
        return 0;
    PyObject *instance = PyErr_GetRaisedException();
    int ok = !PyErr_Occurred() && instance &&
             Py_IS_TYPE(instance, (PyTypeObject *)expected);
    Py_XDECREF(instance);
    return ok;
}

static int probe(void)
{
    PyObject *code = Py_CompileString("1", "<probe>", Py_eval_input);
    PyObject *globals = PyDict_New();
    PyObject *key = PyUnicode_FromString("key");
    if (!code || !globals || !key)
        return 1;

    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &previous);
    PyMemAllocatorEx temporary = previous;
    temporary.malloc = fail_vector;
    PyObject *kws[] = {key, Py_None};
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &temporary);
    PyObject *result = client_extended(code, globals, NULL, NULL, 0, kws, 1,
                                       NULL, 0, NULL, NULL);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &previous);
    if (!refused || result || PyErr_Occurred())
        return 2;

    refused = 0;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &temporary);
    result = client_checked_extended(code, globals, NULL, NULL, 0, kws, 1,
                                     NULL, 0, NULL, NULL);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &previous);
    if (!refused || result || !capture_once(PyExc_MemoryError))
        return 6;

    PyObject *target = PyRun_String("lambda key: key", Py_eval_input,
                                    globals, globals);
    if (!target)
        return 7;
    PyObject *repeated[] = {key, Py_None, key, Py_None};
    result = client_checked_extended(PyFunction_GetCode(target), globals, NULL,
                                     NULL, 0, repeated, 2, NULL, 0, NULL, NULL);
    int rejected = !result && capture_once(PyExc_TypeError);
    Py_XDECREF(result);
    Py_DECREF(target);
    if (!rejected)
        return 8;

    PyFrameObject *frame = PyFrame_New(PyThreadState_Get(), (PyCodeObject *)code,
                                       globals, globals);
    PyObject *error = PyObject_CallNoArgs(PyExc_ValueError);
    if (!frame || !error)
        return 3;

    PyInterpreterState *interp = PyInterpreterState_Get();
    _PyFrameEvalFunction saved = _PyInterpreterState_GetEvalFrameFunc(interp);
    _PyInterpreterState_SetEvalFrameFunc(interp, observe_frame);
    observed = -1;
    PyObject *plain = client_frame(frame);
    struct _PyInterpreterFrame *first = seen;
    int ok = observed == 0 && first && plain == Py_None;
    observed = -1;
    PyObject *resumed = client_resume(frame);
    ok = ok && observed == 0 && first == seen && resumed == Py_None;
    PyErr_SetRaisedException(Py_NewRef(error));
    PyObject *thrown = client_frame_ex(frame, 7);
    ok = ok && observed == 7 && first == seen && thrown == error && !PyErr_Occurred();
    _PyInterpreterState_SetEvalFrameFunc(interp, saved);

    Py_XDECREF(plain);
    Py_XDECREF(resumed);
    Py_XDECREF(thrown);
    Py_DECREF(frame);
    Py_DECREF(error);
    Py_DECREF(code);
    Py_DECREF(globals);
    Py_DECREF(key);
    return ok ? 0 : 4;
}

int main(void)
{
    Py_Initialize();
    int status = probe();
    if (PyErr_Occurred())
        PyErr_Print();
    return Py_FinalizeEx() < 0 ? 5 : status;
}
