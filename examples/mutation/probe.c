/* CPython-only observer. Refuse one set resize in this isolated
   process. The Limited API wrappers stay separate from these hooks. */
#include <Python.h>

int client_set_add(PyObject *, PyObject *);
int client_set_contains(PyObject *, PyObject *);
int client_set_discard(PyObject *, PyObject *);
PyObject *client_set_pop(PyObject *);

static PyMemAllocatorEx previous;
static int refused;

static void *refuse_resize(void *ctx, size_t size)
{
    if (!refused && size == 32 * sizeof(setentry)) {
        refused = 1;
        return NULL;
    }
    return previous.malloc(ctx, size);
}

static int resize_failure(void)
{
    PyObject *set = PySet_New(NULL);
    PyObject *last = PyLong_FromLong(1004);
    if (!set || !last)
        return 1;
    for (int i = 0; i < 4; i++) {
        PyObject *n = PyLong_FromLong(i);
        if (!n || client_set_add(set, n) < 0)
            return 2;
        Py_DECREF(n);
    }
    Py_ssize_t before = Py_REFCNT(last);
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &previous);
    PyMemAllocatorEx temporary = previous;
    temporary.malloc = refuse_resize;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &temporary);
    int status = client_set_add(set, last);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &previous);
    if (!refused || status != -1 || !PyErr_ExceptionMatches(PyExc_MemoryError))
        return 3;
    PyErr_Clear();
    if (PySet_Size(set) != 5 || client_set_contains(set, last) != 1 ||
        Py_REFCNT(last) != before + 1 || ((PySetObject *)set)->mask != 7)
        return 4;
    if (client_set_discard(set, last) != 1 || Py_REFCNT(last) != before)
        return 5;
    Py_DECREF(set);
    Py_DECREF(last);
    return 0;
}

static int last_dummy(void)
{
    PyObject *set = PySet_New(NULL);
    if (!set)
        return 6;
    /* Hashes below 32 with the same low bits visit slots 0, 1, 6, 7. */
    for (int i = 0; i < 3; i++) {
        PyObject *n = PyLong_FromLong(i * 8);
        if (!n || client_set_add(set, n) < 0)
            return 7;
        Py_DECREF(n);
    }
    for (int i = 0; i < 2; i++) {
        PyObject *n = PyLong_FromLong(i * 8);
        if (!n || client_set_discard(set, n) != 1)
            return 8;
        Py_DECREF(n);
    }
    PyObject *n = PyLong_FromLong(24);
    if (!n || client_set_add(set, n) < 0)
        return 9;
    PySetObject *so = (PySetObject *)set;
    if (so->used != 2 || so->fill != 3 || so->table[1].key != n)
        return 10;
    PyObject *first = client_set_pop(set);
    if (first != n || so->finger != 2)
        return 11;
    PyObject *second = client_set_pop(set);
    if (!second || PyLong_AsLong(second) != 16 || so->finger != 7)
        return 12;
    Py_DECREF(first);
    Py_DECREF(second);
    Py_DECREF(n);
    Py_DECREF(set);
    return 0;
}

int main(void)
{
    Py_Initialize();
    int status = resize_failure();
    if (!status)
        status = last_dummy();
    if (PyErr_Occurred())
        PyErr_Print();
    return Py_FinalizeEx() < 0 ? 13 : status;
}
