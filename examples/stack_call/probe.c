/* CPython-only observer. Inject a failure into the six-entry stack
   allocation and check all six occurrences of a transferred identity. */
#include <Python.h>

extern PyObject *client_six(PyObject *, const char *, PyObject *, PyObject *,
                            PyObject *, PyObject *, PyObject *, PyObject *);
static PyMemAllocatorEx saved;
static int armed, failed, called;

static void *intercept(void *context, size_t n)
{
    if (armed && n == 6 * sizeof(PyObject *)) {
        armed = 0;
        failed++;
        return NULL;
    }
    return saved.malloc(context, n);
}

static PyObject *accept(PyObject *self, PyObject *args)
{
    called++;
    if (PyTuple_Size(args) != 6) {
        PyErr_SetString(PyExc_AssertionError, "expected six arguments");
        return NULL;
    }
    for (Py_ssize_t i = 1; i < 6; ++i) {
        if (PyTuple_GetItem(args, i) != PyTuple_GetItem(args, 0)) {
            PyErr_SetString(PyExc_AssertionError, "missing alias");
            return NULL;
        }
    }
    return Py_NewRef(Py_None);
}

static PyMethodDef method = {"accept", accept, METH_VARARGS, NULL};

static int test(PyObject *fn, PyObject *x, int inject, int grouped)
{
    Py_ssize_t start = Py_REFCNT(x);
    for (int i = 0; i < 6; ++i)
        Py_IncRef(x);
    PyMemAllocatorEx hook = saved;
    hook.malloc = intercept;
    failed = called = 0;
    armed = inject;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &hook);
    PyObject *result = client_six(fn, grouped ? "(NNNNNN)" : "NNNNNN", x, x, x, x, x, x);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &saved);
    Py_ssize_t left = Py_REFCNT(x) - start;
    int early = inject && !grouped;
    int ok = failed == early && called == !early && left == (early ? 6 : 0);
    ok = ok && (early ? !result && PyErr_ExceptionMatches(PyExc_MemoryError)
                      : result == Py_None && !PyErr_Occurred());
    PyErr_Clear();
    Py_XDECREF(result);
    for (Py_ssize_t i = 0; i < left; ++i)
        Py_DecRef(x);
    return ok;
}

int main(void)
{
    Py_Initialize();
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &saved);
    PyObject *fn = PyCFunction_New(&method, NULL);
    PyObject *x = PyList_New(0);
    int ok = fn && x && test(fn, x, 0, 0) && test(fn, x, 1, 0)
                     && test(fn, x, 0, 1) && test(fn, x, 1, 1);
    Py_XDECREF(x);
    Py_XDECREF(fn);
    return Py_FinalizeEx() < 0 ? 2 : !ok;
}
