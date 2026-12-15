/* Full-header allocator hook in a separate CPython process. */
#include <Python.h>

PyObject *client_check(const char *, const char *);

static PyMemAllocatorEx previous;
static int refused;

static void *fail_once(void *ctx, size_t size)
{
    if (!refused) {
        refused = 1;
        return NULL;
    }
    return previous.malloc(ctx, size);
}

int main(void)
{
    Py_Initialize();
    PyMem_GetAllocator(PYMEM_DOMAIN_OBJ, &previous);
    PyMemAllocatorEx temporary = previous;
    temporary.malloc = fail_once;
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &temporary);
    PyObject *error = client_check("format <%s>", "input");
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &previous);
    int ok = refused && error && !PyErr_Occurred() &&
             PyObject_IsInstance(error, PyExc_MemoryError) == 1;
    Py_XDECREF(error);
    return Py_FinalizeEx() < 0 || !ok;
}
