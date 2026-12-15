/* CPython-only rollback check in a separate interpreter process.
   Refuse selected reallocations of the selected list's item buffer. */
#include <Python.h>

PyObject *client_list_pop(PyObject *, Py_ssize_t);
Py_ssize_t client_list_pop_length(PyObject *, Py_ssize_t);
PyObject *client_retry_pop(PyObject *, Py_ssize_t);
Py_ssize_t client_retry_length(PyObject *, Py_ssize_t);
Py_ssize_t client_reject_length(PyObject *);

static PyMemAllocatorEx previous;
static void *target;
static int refused, limit;

static void *fail_resizes(void *ctx, void *ptr, size_t size)
{
    if (refused < limit && ptr == target) {
        ++refused;
        return NULL;
    }
    return previous.realloc(ctx, ptr, size);
}

static void refuse_resizes(PyObject *xs, int failures)
{
    target = ((PyListObject *)xs)->ob_item;
    refused = 0;
    limit = failures;
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &previous);
    PyMemAllocatorEx hook = previous;
    hook.realloc = fail_resizes;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &hook);
}

static int check_rollback(int self, int measure)
{
    int result = 1;
    PyObject *xs = PyList_New(0);
    if (!xs)
        return result;
    PyObject *first = self ? Py_NewRef(xs) : PyList_New(0);
    PyObject *second = PyList_New(0);
    PyObject *picked = NULL;
    if (!first || !second || PyList_Append(xs, first) || PyList_Append(xs, second))
        goto done;

    /* Two append operations give capacity four in this build. Removing
       the first item moves the second before list_resize tries to shrink. */
    Py_ssize_t refs = Py_REFCNT(first);
    refuse_resizes(xs, 1);
    Py_ssize_t length = -1;
    if (measure)
        length = client_list_pop_length(xs, -2);
    else
        picked = client_list_pop(xs, -2);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &previous);
    result = 2;
    if (!refused || picked || length != -1 || !PyErr_ExceptionMatches(PyExc_MemoryError))
        goto done;
    PyErr_Clear();
    result = 3;
    if (PyList_Size(xs) != 2 || PyList_GetItem(xs, 0) != first ||
        PyList_GetItem(xs, 1) != second || Py_REFCNT(first) != refs)
        goto done;

    /* On retry, measuring a self reference sees the one remaining cell.
       An independent first list stays empty. A returned pointer owns the
       removed edge's claim, while the measuring client drops its result. */
    result = 4;
    if (measure) {
        if (client_list_pop_length(xs, -2) != (self ? 1 : 0))
            goto done;
    } else {
        picked = client_list_pop(xs, -2);
        if (picked != first)
            goto done;
    }
    if (PyList_Size(xs) != 1 || PyList_GetItem(xs, 0) != second ||
        Py_REFCNT(first) != refs - measure || PyErr_Occurred())
        goto done;
    result = 0;
done:
    Py_XDECREF(picked);
    Py_XDECREF(first);
    Py_XDECREF(second);
    Py_DECREF(xs);
    return result;
}

/* Use the same receiver, argument and length slot twice. Rejecting the
   resize leaves both cells, while retrying reaches the failing slot.
   Both calls signal MemoryError through the same negative sentinel. */
static int check_same_error(PyObject *xs)
{
    if (PyList_Append(xs, xs) || PyList_Append(xs, Py_True))
        return 8;
    Py_ssize_t refs = Py_REFCNT(xs);
    refuse_resizes(xs, 1);
    Py_ssize_t n = client_list_pop_length(xs, -2);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &previous);
    if (!refused || n != -1 || !PyErr_ExceptionMatches(PyExc_MemoryError))
        return 9;
    PyErr_Clear();
    if (PyList_GET_SIZE(xs) != 2 || PyList_GET_ITEM(xs, 0) != xs ||
        PyList_GET_ITEM(xs, 1) != Py_True || Py_REFCNT(xs) != refs)
        return 10;
    n = client_list_pop_length(xs, -2);
    if (n != -1 || !PyErr_ExceptionMatches(PyExc_MemoryError))
        return 11;
    PyErr_Clear();
    if (PyList_GET_SIZE(xs) != 1 || PyList_GET_ITEM(xs, 0) != Py_True ||
        Py_REFCNT(xs) != refs - 1)
        return 12;
    return 0;
}

/* Test the direct path, a failed resize then success, and
   propagation of a second refusal. A raising slot runs after the successful
   retry and must never trigger another deletion. */
static int check_retry(PyObject *xs, PyObject *first, int failures, int measure, int raises)
{
    if (PyList_Append(xs, first) || PyList_Append(xs, Py_True))
        return 13;
    Py_ssize_t refs = Py_REFCNT(first);
    Py_ssize_t receiver_refs = Py_REFCNT(xs);
    PyObject *owned = NULL;
    Py_ssize_t n = -1;
    refuse_resizes(xs, failures);
    if (measure)
        n = client_retry_length(xs, -2);
    else
        owned = client_retry_pop(xs, -2);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &previous);

    int result = 14;
    if (refused != failures || (xs != first && Py_REFCNT(xs) != receiver_refs))
        goto done;
    if (failures == 2 || raises) {
        if (owned || n != -1 || !PyErr_ExceptionMatches(PyExc_MemoryError))
            goto done;
        PyErr_Clear();
    } else if (PyErr_Occurred() || (measure ? n != (first == xs ? 1 : 0) : owned != first)) {
        goto done;
    }
    result = 15;
    if (failures == 2) {
        if (PyList_GET_SIZE(xs) != 2 || PyList_GET_ITEM(xs, 0) != first ||
            PyList_GET_ITEM(xs, 1) != Py_True || Py_REFCNT(first) != refs)
            goto done;
    } else if (PyList_GET_SIZE(xs) != 1 || PyList_GET_ITEM(xs, 0) != Py_True ||
               Py_REFCNT(first) != refs - measure) {
        goto done;
    }
    if (first != xs && PyList_GET_SIZE(first) != 0)
        goto done;
    result = 0;
done:
    Py_XDECREF(owned);
    if (!result && PyList_SetSlice(xs, 0, PY_SSIZE_T_MAX, NULL))
        return 16;
    return result;
}

/* The slot raises MemoryError after successful removal. Unlike the
   allocator failure, this error must leave the shorter list in place. */
static int check_committed_error(void)
{
    static PyType_Slot slots[] = {
        {Py_sq_length, (void *)client_reject_length},
        {0, NULL}
    };
    static PyType_Spec spec = {
        .name = "snakeeyes.BrokenList",
        .flags = Py_TPFLAGS_DEFAULT,
        .slots = slots
    };
    int result = 5;
    PyObject *bases = PyTuple_Pack(1, &PyList_Type);
    if (!bases)
        return result;
    PyObject *type = PyType_FromSpecWithBases(&spec, bases);
    Py_DECREF(bases);
    if (!type)
        return result;
    PyObject *xs = PyObject_CallNoArgs(type);
    Py_DECREF(type);
    if (!xs)
        return result;
    for (int failures = 0; failures <= 2; ++failures) {
        result = check_retry(xs, xs, failures, 1, 1);
        if (result)
            goto done;
    }
    result = check_same_error(xs);
    if (result)
        goto done;
    result = 5;
    if (PyList_SetSlice(xs, 0, 1, NULL) ||
        PyList_Append(xs, Py_None) || PyList_Append(xs, Py_True) ||
        PyList_Append(xs, xs))
        goto done;

    Py_ssize_t refs = Py_REFCNT(xs);
    result = 6;
    if (client_list_pop_length(xs, -1) != -1 || !PyErr_ExceptionMatches(PyExc_MemoryError))
        goto done;
    PyErr_Clear();
    result = 7;
    if (PyList_GET_SIZE(xs) != 2 || PyList_GET_ITEM(xs, 0) != Py_None ||
        PyList_GET_ITEM(xs, 1) != Py_True || Py_REFCNT(xs) != refs - 1)
        goto done;
    result = 0;
done:
    Py_DECREF(xs);
    return result;
}

int main(void)
{
    Py_Initialize();
    int result = check_rollback(0, 0);
    if (!result)
        result = check_rollback(1, 0);
    if (!result)
        result = check_rollback(0, 1);
    if (!result)
        result = check_rollback(1, 1);
    PyObject *xs = PyList_New(0);
    PyObject *other = PyList_New(0);
    if (!xs || !other)
        result = 17;
    for (int failures = 0; !result && failures <= 2; ++failures)
        for (int measure = 0; !result && measure <= 1; ++measure)
            for (int self = 0; !result && self <= 1; ++self)
                result = check_retry(xs, self ? xs : other, failures, measure, 0);
    Py_XDECREF(other);
    Py_XDECREF(xs);
    if (!result)
        result = check_committed_error();
    if (PyErr_Occurred())
        PyErr_Print();
    if (Py_FinalizeEx() < 0)
        return 5;
    return result;
}
