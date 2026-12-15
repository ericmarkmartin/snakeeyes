/* CPython-only observer. The client uses only Python.h in Limited API mode.
   Exercise both allocation failures in do_mktuple / do_ignore. */
#include <Python.h>
extern PyObject *client_two(const char *, PyObject *, PyObject *);

static PyMemAllocatorEx saved;
static size_t request;
static unsigned failures;
static int order, left = 1, right = 2;

static void *observe(void *ctx, size_t n)
{
    if (!request)
        request = n;
    if (n == request && failures) {
        failures--;
        return NULL;
    }
    return saved.malloc(ctx, n);
}

static void retire(PyObject *cap)
{
    int *id = PyCapsule_GetPointer(cap, NULL);
    order = 10 * order + (id ? *id : 0);
}

static int run_case(PyMemAllocatorEx *hook, unsigned count, int expected)
{
    PyObject *x = PyCapsule_New(&left, NULL, retire);
    PyObject *y = PyCapsule_New(&right, NULL, retire);
    if (!x || !y) {
        Py_XDECREF(x);
        Py_XDECREF(y);
        return 0;
    }
    /* A full collection clears the cached pairs. */
    PyGC_Collect();
    failures = count;
    order = 0;
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, hook);
    PyObject *pair = client_two("NN", x, y);
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &saved);
    int ok = !failures && !pair && PyErr_ExceptionMatches(PyExc_MemoryError);
    Py_XDECREF(pair);
    PyErr_Clear();
    return ok && order == expected;
}

int main(void)
{
    Py_Initialize();
    PyMem_GetAllocator(PYMEM_DOMAIN_OBJ, &saved);
    PyMemAllocatorEx hook = saved;
    hook.malloc = observe;
    /* Measure the request instead of assuming the size of a GC header. */
    PyGC_Collect();
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &hook);
    PyObject *trial = PyTuple_New(2);
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &saved);
    int ok = trial && request;
    Py_XDECREF(trial);
    /* Successful scratch tuple releases right to left. Without it, the
       loop releases each transferred item as soon as it reads it. */
    ok = ok && run_case(&hook, 1, 21) && run_case(&hook, 2, 12);
    return Py_FinalizeEx() < 0 ? 2 : !ok;
}
