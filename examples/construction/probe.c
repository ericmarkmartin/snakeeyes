/* Full-header CPython probe. Run in its own interpreter, separately
   from the Limited API client. The selected build has 16 reserve
   errors and a two-word GC prefix on tuple and capsule allocations. */
#include <Python.h>
#include <stdint.h>
#include <stdio.h>

PyObject *client_tuple_witness(PyObject *, void *);

enum { RESERVE = 16, ONE_TUPLE = 48, CAPSULE = 80 };
static PyMemAllocatorEx previous;
static size_t reject;
static int refused, tuples, capsules;
static uintptr_t allocated_tuple;

static void *observe_malloc(void *ctx, size_t size)
{
    tuples += size == ONE_TUPLE;
    capsules += size == CAPSULE;
    if (reject && !refused && size == reject) {
        refused = 1;
        return NULL;
    }
    void *p = previous.malloc(ctx, size);
    if (p && size == ONE_TUPLE)
        allocated_tuple = (uintptr_t)((char *)p + 2 * sizeof(uintptr_t));
    return p;
}

static PyObject *run(PyObject *value, PyObject **seen, size_t fail)
{
    reject = fail;
    refused = tuples = capsules = 0;
    allocated_tuple = 0;
    PyMem_GetAllocator(PYMEM_DOMAIN_OBJ, &previous);
    PyMemAllocatorEx hook = previous;
    hook.malloc = observe_malloc;
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &hook);
    PyObject *result = client_tuple_witness(value, seen);
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &previous);
    return result;
}

/* Hold every available instance to reach the last-resort singleton.
   Optionally return one instance to the reserve immediately before
   the failing operation, so its identity is known in either case. */
static int check(int warm, int reuse, size_t fail)
{
    PyObject *held[RESERVE] = {0};
    PyObject *fallback = NULL, *error = NULL, *result = NULL;
    PyObject *value = PyList_New(0);
    PyObject *seen = Py_None;
    int status = 1;
    if (!value)
        goto done;
    for (int i = 0; i < RESERVE; ++i) {
        PyErr_NoMemory();
        held[i] = PyErr_GetRaisedException();
        if (!held[i] || (PyObject *)Py_TYPE(held[i]) != PyExc_MemoryError)
            goto done;
    }
    PyErr_NoMemory();
    fallback = PyErr_GetRaisedException();
    if (!fallback || (PyObject *)Py_TYPE(fallback) != PyExc_MemoryError)
        goto done;
    for (int i = 0; i < RESERVE; ++i)
        if (held[i] == fallback)
            goto done;

    /* A full collection clears the tuple buckets. Use a known head
       for the hit, and leave the bucket empty for both miss cases. */
    PyGC_Collect();
    uintptr_t head = 0;
    if (warm) {
        PyObject *tuple = PyTuple_New(1);
        if (!tuple)
            goto done;
        head = (uintptr_t)tuple;
        Py_DECREF(tuple);
    }
    uintptr_t expected = (uintptr_t)(reuse ? held[0] : fallback);
    if (reuse)
        Py_CLEAR(held[0]);

    Py_ssize_t refs = Py_REFCNT(value);
    result = run(value, &seen, fail);
    status = 2;
    if (!refused || result || tuples != !warm || capsules != (fail == CAPSULE))
        goto done;
    error = PyErr_GetRaisedException();
    status = 3;
    if (!error || (uintptr_t)error != expected || seen != Py_None ||
        Py_REFCNT(value) != refs || (reuse && !PyObject_GC_IsTracked(error)))
        goto done;
    if (!warm)
        head = allocated_tuple;

    /* Keep the exception alive. If a tuple was allocated, cleanup
       must have cached it. Check both the address and malloc traffic. */
    result = run(value, &seen, 0);
    status = 4;
    if (!result || PyErr_Occurred() || refused || capsules != 1 ||
        tuples != (fail == ONE_TUPLE) || (fail == CAPSULE && (uintptr_t)result != head))
        goto done;
    status = 5;
    if (!PyTuple_CheckExact(result) || PyTuple_GET_SIZE(result) != 1 ||
        PyTuple_GET_ITEM(result, 0) != value || seen != value ||
        Py_REFCNT(value) != refs + 1 || !PyObject_GC_IsTracked(result))
        goto done;
    Py_CLEAR(result);
    PyGC_Collect();
    status = 6;
    if (Py_REFCNT(value) == refs && !PyErr_Occurred())
        status = 0;
done:
    Py_XDECREF(result);
    Py_XDECREF(error);
    Py_XDECREF(fallback);
    for (int i = 0; i < RESERVE; ++i)
        Py_XDECREF(held[i]);
    Py_XDECREF(value);
    if (status)
        fprintf(stderr, "tuple witness failed at %d (warm=%d reuse=%d size=%zu)\n",
                status, warm, reuse, fail);
    return status;
}

int main(void)
{
    Py_Initialize();
    int status = 0;
    for (int reuse = 0; !status && reuse <= 1; ++reuse) {
        status = check(0, reuse, ONE_TUPLE);
        if (!status)
            status = check(0, reuse, CAPSULE);
        if (!status)
            status = check(1, reuse, CAPSULE);
    }
    if (PyErr_Occurred())
        PyErr_Print();
    if (Py_FinalizeEx() < 0)
        return 7;
    return status;
}
