/* Full-header probe in a separate CPython process. Only the allocator
   call after a successful repr can be refused. The test keeps its own
   reference to the result to check both releases without using a
   dangling pointer. */
#include <Python.h>

PyObject *client_retry(const char *, va_list);

static PyMemAllocatorEx previous;
static PyObject *temporary;
static int fail_write, armed, refused, repr_calls, str_calls;
static Py_ssize_t during_write, at_str;

static void *fail_once(void *ctx, size_t size)
{
    if (armed) {
        armed = 0;
        refused = 1;
        during_write = Py_REFCNT(temporary);
        return NULL;
    }
    return previous.malloc(ctx, size);
}

static PyObject *repr_slot(PyObject *self)
{
    repr_calls++;
    if (repr_calls == 1) {
        PyErr_SetString(PyExc_LookupError, "first attempt");
        return NULL;
    }
    armed = fail_write;
    return Py_NewRef(temporary);
}

static PyObject *str_slot(PyObject *self)
{
    str_calls++;
    at_str = Py_REFCNT(temporary);
    return PyUnicode_FromString("S");
}

static PyType_Slot slots[] = {
    {Py_tp_repr, repr_slot}, {Py_tp_str, str_slot}, {0, NULL}
};
static PyType_Spec spec = {
    "snakeeyes.Receiver", sizeof(PyObject), 0, Py_TPFLAGS_DEFAULT, slots
};

static PyObject *retry(const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    PyObject *result = client_retry(fmt, args);
    va_end(args);
    return result;
}

static int test(PyObject *receiver, int fail)
{
    fail_write = fail;
    armed = refused = str_calls = repr_calls = 0;
    during_write = at_str = -1;
    Py_ssize_t start = Py_REFCNT(temporary);
    PyMem_GetAllocator(PYMEM_DOMAIN_OBJ, &previous);
    PyMemAllocatorEx hook = previous;
    hook.malloc = fail_once;
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &hook);
    PyObject *result = retry("%R:%S", receiver, receiver);
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &previous);
    int ok = repr_calls == 2 && refused == fail && Py_REFCNT(temporary) == start;
    if (fail) {
        ok = ok && !result && PyErr_ExceptionMatches(PyExc_MemoryError) &&
             during_write == start + 1 && str_calls == 0;
        PyErr_Clear();
    }
    else {
        ok = ok && result && !PyErr_Occurred() && str_calls == 1 &&
             at_str == start && PyUnicode_CompareWithASCIIString(result, "R:S") == 0;
    }
    Py_XDECREF(result);
    return ok;
}

int main(void)
{
    Py_Initialize();
    PyObject *cls = PyType_FromSpec(&spec);
    PyObject *receiver = cls ? PyObject_CallNoArgs(cls) : NULL;
    temporary = PyUnicode_New(1, 127);
    if (temporary) {
        PyUnicode_WRITE(PyUnicode_1BYTE_KIND, PyUnicode_DATA(temporary), 0, 'R');
    }
    int ok = receiver && temporary && test(receiver, 0) && test(receiver, 1);
    Py_XDECREF(temporary);
    Py_XDECREF(receiver);
    Py_XDECREF(cls);
    if (PyErr_Occurred()) {
        PyErr_Print();
        ok = 0;
    }
    return Py_FinalizeEx() < 0 || !ok;
}
