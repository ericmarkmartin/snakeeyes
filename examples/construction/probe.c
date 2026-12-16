/* Full-header CPython probe. Run in its own interpreter, separately
   from the Limited API client. The selected build has 16 reserve
   errors and a two-word GC prefix on tuple and capsule allocations. */
#include <Python.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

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
   Return up to two in reverse order. The next two addresses are now
   known even when both errors will be the same singleton. */
static int check(int warm, int available, size_t fail, int combined, size_t again)
{
    PyObject *held[RESERVE] = {0};
    PyObject *fallback = NULL, *error = NULL, *second = NULL, *result = NULL;
    PyObject *value = PyList_New(0);
    PyObject *seen = Py_None;
    unsigned char original[sizeof seen];
    /* No interpretation of the initial bytes is required. */
    if (available == 2)
        memset(&seen, 0xa5, sizeof seen);
    memcpy(original, &seen, sizeof seen);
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
    uintptr_t expected = (uintptr_t)(available ? held[0] : fallback);
    uintptr_t expected_second = (uintptr_t)(available > 1 ? held[1] : fallback);
    for (int i = available; i > 0; --i)
        Py_CLEAR(held[i - 1]);

    Py_ssize_t refs = Py_REFCNT(value);
    result = run(value, &seen, fail, combined ? &error : NULL, again);
    status = 2;
    if (refused != 1 + !!again || tuples != !warm + (combined && fail == ONE_TUPLE) ||
        capsules != (fail == CAPSULE) + (combined && again != ONE_TUPLE))
        goto done;
    if (!warm)
        head = allocated_tuple;
    if (!combined || again) {
        /* Same readback as the client_restore_and_check wrapper.
           Reinstalling cannot discard an old exception here. */
        if (result || PyErr_Occurred() != PyExc_MemoryError)
            goto done;
        PyErr_SetRaisedException(PyErr_GetRaisedException());
        if (PyErr_Occurred() != PyExc_MemoryError)
            goto done;
        if (again) {
            second = PyErr_GetRaisedException();
            if (!second || (uintptr_t)second != expected_second ||
                (available > 1 && !PyObject_GC_IsTracked(second)))
                goto done;
        } else {
            error = PyErr_GetRaisedException();
        }
    }
    status = 3;
    if (!error || (uintptr_t)error != expected || PyErr_Occurred() ||
        (available && !PyObject_GC_IsTracked(error)))
        goto done;

    /* Keep every exception alive. If the last attempt failed, any
       tuple it allocated must already be available for reuse. */
    if (!combined || again) {
        if (memcmp(&seen, original, sizeof seen) || Py_REFCNT(value) != refs)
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
        fprintf(stderr, "tuple witness failed at %d (warm=%d available=%d sizes=%zu,%zu combined=%d)\n",
                status, warm, available, fail, again, combined);
    return status;
}

int main(void)
{
    Py_Initialize();
    int status = 0;
    for (int available = 0; !status && available <= 2; ++available) {
        for (int warm = 0; !status && warm <= 1; ++warm) {
            for (int combined = 0; !status && combined <= 1; ++combined) {
                if (!warm)
                    status = check(0, available, ONE_TUPLE, combined, 0);
                if (!status)
                    status = check(warm, available, CAPSULE, combined, 0);
            }
            if (!status && !warm)
                status = check(0, available, ONE_TUPLE, 1, ONE_TUPLE);
            if (!status && !warm)
                status = check(0, available, ONE_TUPLE, 1, CAPSULE);
            if (!status)
                status = check(warm, available, CAPSULE, 1, CAPSULE);
        }
    }
    if (PyErr_Occurred())
        PyErr_Print();
    if (Py_FinalizeEx() < 0)
        return 7;
    return status;
}
