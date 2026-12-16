/* Full-header CPython probe. Run in its own interpreter, separately
   from the Limited API client. The selected build has 16 reserve
   errors and a two-word GC prefix on tuple and capsule allocations. */
#include <Python.h>
#include <stdint.h>
#include <stdio.h>

PyObject *client_tuple_witness(PyObject *, void *);
PyObject *client_tuple_retry(PyObject *, void *, PyObject **);

enum { RESERVE = 16, ONE_TUPLE = 48, CAPSULE = 80 };
static PyMemAllocatorEx previous;
static size_t reject, reject_again;
static int refused, tuples, capsules;
static uintptr_t allocated_tuple;

static void *observe_malloc(void *ctx, size_t size)
{
    tuples += size == ONE_TUPLE;
    capsules += size == CAPSULE;
    if ((refused == 0 && reject && size == reject) ||
        (refused == 1 && reject_again && size == reject_again)) {
        ++refused;
        return NULL;
    }
    void *p = previous.malloc(ctx, size);
    if (p && size == ONE_TUPLE)
        allocated_tuple = (uintptr_t)((char *)p + 2 * sizeof(uintptr_t));
    return p;
}

static PyObject *run(PyObject *value, PyObject **seen, size_t fail,
                     PyObject **saved, size_t again)
{
    reject = fail;
    reject_again = again;
    refused = tuples = capsules = 0;
    allocated_tuple = 0;
    PyMem_GetAllocator(PYMEM_DOMAIN_OBJ, &previous);
    PyMemAllocatorEx hook = previous;
    hook.malloc = observe_malloc;
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &hook);
    PyObject *result = saved ? client_tuple_retry(value, seen, saved)
                             : client_tuple_witness(value, seen);
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &previous);
    return result;
}

/* Hold every available instance to reach the last-resort singleton.
   Optionally return one instance to the reserve immediately before
   the failing operation, so its identity is known in either case. */
static int check(int warm, int reuse, size_t fail, int combined, size_t again)
{
    PyObject *held[RESERVE] = {0};
    PyObject *fallback = NULL, *error = NULL, *second = NULL, *result = NULL;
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
    result = run(value, &seen, fail, combined ? &error : NULL, again);
    status = 2;
    if (refused != 1 + !!again || tuples != !warm + (combined && fail == ONE_TUPLE) ||
        capsules != (fail == CAPSULE) + (combined && again != ONE_TUPLE))
        goto done;
    if (!warm)
        head = allocated_tuple;
    if (!combined) {
        if (result)
            goto done;
        error = PyErr_GetRaisedException();
    } else if (again) {
        /* The one available instance (if any) is now held in error.
           A second failure must select the last-resort singleton. */
        if (result)
            goto done;
        second = PyErr_GetRaisedException();
        if (!second || second != fallback)
            goto done;
    }
    status = 3;
    if (!error || (uintptr_t)error != expected || PyErr_Occurred() ||
        (reuse && !PyObject_GC_IsTracked(error)))
        goto done;

    /* Keep every exception alive. If the last attempt failed, any
       tuple it allocated must already be available for reuse. */
    if (!combined || again) {
        if (seen != Py_None || Py_REFCNT(value) != refs)
            goto done;
        result = run(value, &seen, 0, NULL, 0);
        if (refused || capsules != 1 || tuples != (head == 0))
            goto done;
    }
    status = 4;
    if (!result || PyErr_Occurred() || (head && (uintptr_t)result != head))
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
    Py_XDECREF(second);
    Py_XDECREF(error);
    Py_XDECREF(fallback);
    for (int i = 0; i < RESERVE; ++i)
        Py_XDECREF(held[i]);
    Py_XDECREF(value);
    if (status)
        fprintf(stderr, "tuple witness failed at %d (warm=%d reuse=%d sizes=%zu,%zu combined=%d)\n",
                status, warm, reuse, fail, again, combined);
    return status;
}

int main(void)
{
    Py_Initialize();
    int status = 0;
    for (int reuse = 0; !status && reuse <= 1; ++reuse) {
        for (int warm = 0; !status && warm <= 1; ++warm) {
            for (int combined = 0; !status && combined <= 1; ++combined) {
                if (!warm)
                    status = check(0, reuse, ONE_TUPLE, combined, 0);
                if (!status)
                    status = check(warm, reuse, CAPSULE, combined, 0);
            }
            if (!status && !warm)
                status = check(0, reuse, ONE_TUPLE, 1, ONE_TUPLE);
            if (!status && !warm)
                status = check(0, reuse, ONE_TUPLE, 1, CAPSULE);
            if (!status)
                status = check(warm, reuse, CAPSULE, 1, CAPSULE);
        }
    }
    if (PyErr_Occurred())
        PyErr_Print();
    if (Py_FinalizeEx() < 0)
        return 7;
    return status;
}
