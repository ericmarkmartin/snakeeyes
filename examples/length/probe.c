/* Full-header observer for mutation and failure during truth and size in an isolated process. */
#include <Python.h>

int client_append_box_truth(PyObject *);
Py_ssize_t client_append_box_length(PyObject *);
Py_ssize_t client_guarded_length(PyObject *);

static PyMemAllocatorEx previous;
static void *target;
static int refused;

static void *refuse_once(void *ctx, void *ptr, size_t bytes)
{
    if (!refused && ptr == target) {
        refused = 1;
        return NULL;
    }
    return previous.realloc(ctx, ptr, bytes);
}

static PyObject *truth_type(int with_bool)
{
    static PyType_Slot slots[] = {
        {Py_nb_bool, client_append_box_truth},
        {Py_sq_length, client_append_box_length},
        {0, NULL},
    };
    PyType_Spec spec = {
        .name = with_bool ? "snakeeyes.TruthProbe" : "snakeeyes.CountProbe",
        .flags = Py_TPFLAGS_DEFAULT,
        .slots = slots + !with_bool,
    };
    PyObject *bases = PyTuple_Pack(1, &PyList_Type);
    if (!bases)
        return NULL;
    PyObject *type = PyType_FromSpecWithBases(&spec, bases);
    Py_DECREF(bases);
    return type;
}

static int matching_slots(PyTypeObject *tp, int with_bool)
{
    inquiry nb = tp->tp_as_number ? tp->tp_as_number->nb_bool : NULL;
    return nb == (with_bool ? client_append_box_truth : NULL) &&
           tp->tp_as_sequence && tp->tp_as_sequence->sq_length == client_append_box_length &&
           tp->tp_as_mapping && tp->tp_as_mapping->mp_length == PyList_Type.tp_as_mapping->mp_length;
}

static Py_ssize_t is_true(PyObject *xs) { return PyObject_IsTrue(xs); }
static Py_ssize_t logical_not(PyObject *xs) { return PyObject_Not(xs); }

static int check_truth(PyObject *type, lenfunc test, Py_ssize_t expected, int spare)
{
    int result = 1;
    PyObject *xs = NULL, *pair = NULL, *item = PyList_New(0);
    if (!item)
        goto done;
    pair = PyTuple_Pack(2, item, item);
    if (!pair)
        goto done;
    if (spare) {
        xs = PyObject_CallNoArgs(type);
        if (!xs || PyList_Append(xs, item) || PyList_Append(xs, item))
            goto done;
    } else {
        xs = PyObject_CallOneArg(type, pair);
        if (!xs)
            goto done;
    }

    PyListObject *list = (PyListObject *)xs;
    Py_ssize_t refs = Py_REFCNT(xs);
    result = 2;
    if (list->allocated != (spare ? 4 : 2))
        goto done;

    /* Restrict the failure to this list's item block. Restore the
       allocator immediately, including on an exceptional return. */
    target = list->ob_item;
    refused = 0;
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &previous);
    PyMemAllocatorEx hook = previous;
    hook.realloc = refuse_once;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &hook);
    Py_ssize_t status = test(xs);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &previous);

    result = 3;
    if (spare) {
        if (refused || list->ob_item != target)
            goto done;
    } else {
        if (!refused || status != -1 || !PyErr_ExceptionMatches(PyExc_MemoryError))
            goto done;
        PyErr_Clear();
        result = 4;
        if (list->ob_item != target || list->allocated != 2 ||
            PyList_GET_SIZE(xs) != 2 || PyList_GET_ITEM(xs, 0) != item ||
            PyList_GET_ITEM(xs, 1) != item || Py_REFCNT(xs) != refs)
            goto done;
        status = test(xs);
    }

    result = 5;
    if (status != expected || PyErr_Occurred() || Py_REFCNT(xs) != refs + 1 ||
        list->allocated != (spare ? 4 : 8) || PyList_GET_SIZE(xs) != 3 ||
        PyList_GET_ITEM(xs, 0) != item || PyList_GET_ITEM(xs, 1) != item ||
        PyList_GET_ITEM(xs, 2) != xs)
        goto done;
    result = 0;
done:
    if (xs && PyList_Clear(xs) < 0)
        result = 6;
    Py_XDECREF(xs);
    Py_XDECREF(pair);
    Py_XDECREF(item);
    return result;
}

int main(void)
{
    Py_Initialize();
    int result = 0;
    for (int with_bool = 0; !result && with_bool <= 1; ++with_bool) {
        PyObject *type = truth_type(with_bool);
        if (!type || !matching_slots((PyTypeObject *)type, with_bool))
            result = 7;
        for (int spare = 0; !result && spare <= 1; ++spare) {
            result = check_truth(type, client_guarded_length, with_bool ? 0 : 7, spare);
            if (!result && with_bool)
                result = check_truth(type, is_true, 0, spare);
            if (!result && with_bool)
                result = check_truth(type, logical_not, 1, spare);
        }
        Py_XDECREF(type);
    }
    if (PyErr_Occurred()) {
        PyErr_Print();
        result = 8;
    }
    return Py_FinalizeEx() < 0 ? 9 : result;
}
