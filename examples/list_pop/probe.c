/* CPython-only rollback check in a separate interpreter process.
   Fail exactly one reallocation of the selected list's item buffer. */
#include <Python.h>

PyObject *client_list_pop(PyObject *, Py_ssize_t);
Py_ssize_t client_list_pop_length(PyObject *, Py_ssize_t);
Py_ssize_t client_reject_length(PyObject *);

static PyMemAllocatorEx previous;
static void *target;
static int refused;

static void *fail_once(void *ctx, void *ptr, size_t size)
{
    if (!refused && ptr == target) {
        refused = 1;
        return NULL;
    }
    return previous.realloc(ctx, ptr, size);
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
    target = ((PyListObject *)xs)->ob_item;
    refused = 0;
    Py_ssize_t refs = Py_REFCNT(first);
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &previous);
    PyMemAllocatorEx hook = previous;
    hook.realloc = fail_once;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &hook);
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

    picked = client_list_pop(xs, -2);
    result = 4;
    if (picked != first || PyList_Size(xs) != 1 || PyList_GetItem(xs, 0) != second ||
        Py_REFCNT(first) != refs || PyErr_Occurred())
        goto done;
    result = 0;
done:
    Py_XDECREF(picked);
    Py_XDECREF(first);
    Py_XDECREF(second);
    Py_DECREF(xs);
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
    if (PyList_Append(xs, Py_None) || PyList_Append(xs, Py_True) ||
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
        result = check_rollback(1, 1);
    if (!result)
        result = check_committed_error();
    if (PyErr_Occurred())
        PyErr_Print();
    if (Py_FinalizeEx() < 0)
        return 5;
    return result;
}
