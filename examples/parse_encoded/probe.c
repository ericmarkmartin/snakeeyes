/* CPython-only observer. Wrap the existing Mem allocator during one
   call on the attached thread and fail only a chosen size. */
#include <Python.h>
#include <string.h>

int client_encode(PyObject *, const char *, const char *, char **);
int client_counted_encode(PyObject *, const char *, const char *, char **, Py_ssize_t *);
int client_encode_pair(PyObject *, const char *, const char *, char **, Py_ssize_t *,
                       const char *, char **, Py_ssize_t *);
Py_ssize_t client_encoded_size(PyObject *, const char *, const char *);

static PyMemAllocatorEx saved;
static int fail_size;
static int refused;
static void *watch;
static int releases;
static int pointer_live;
static char **slot;

static void *observe_alloc(void *ctx, size_t n)
{
    if (n == fail_size && !refused) {
        refused++;
        return NULL;
    }
    void *block = saved.malloc(ctx, n);
    if (n == 38 && block && !watch) {
        watch = block;
    }
    return block;
}

static void observe_free(void *ctx, void *p)
{
    if (p && p == watch) {
        releases++;
        pointer_live = slot && *slot == p;
        watch = NULL;
    }
    saved.free(ctx, p);
}

static int run(int mode, PyObject *args)
{
    PyMemAllocatorEx wrapped;
    char *first = mode == 0 ? (char *)"initial" : NULL;
    char *second = NULL;
    Py_ssize_t n = 100, k = 101;
    watch = NULL;
    refused = releases = pointer_live = 0;
    fail_size = mode == 2 ? 49 : mode == 3 ? 0 : 38;
    slot = &first;
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &saved);
    wrapped = saved;
    wrapped.malloc = observe_alloc;
    wrapped.free = observe_free;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &wrapped);
    Py_ssize_t result;
    if (mode == 0)
        result = client_encode(args, "et", NULL, &first);
    else if (mode == 1)
        result = client_counted_encode(args, "et#", NULL, &first, &n);
    else if (mode == 2)
        result = client_encode_pair(args, "et#et#", NULL, &first, &n, NULL, &second, &k);
    else
        result = client_encoded_size(args, "et#", NULL);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &saved);
    slot = NULL;
    if (mode == 3)
        return result != 37 || PyErr_Occurred() || releases != 1 || watch;
    int bad = result || !PyErr_ExceptionMatches(PyExc_MemoryError) ||
              refused != 1 || first || second || watch || k != 101 ||
              n != (mode == 2 ? 37 : 100) ||
              releases != (mode == 2) || pointer_live != (mode == 2);
    PyErr_Clear();
    return bad;
}

int main(void)
{
    Py_Initialize();
    char bytes[48];
    memset(bytes, 'x', sizeof bytes);
    PyObject *a = PyBytes_FromStringAndSize(bytes, 37);
    PyObject *b = PyBytes_FromStringAndSize(bytes, 48);
    if (!a || !b)
        return 1;
    PyObject *one = PyTuple_Pack(1, a);
    PyObject *two = PyTuple_Pack(2, a, b);
    if (!one || !two)
        return 1;
    int bad = 0;
    for (int mode = 0; mode < 4; ++mode) {
        if (run(mode, mode == 2 ? two : one)) {
            fprintf(stderr, "encoded allocation probe failed in mode %d\n", mode);
            bad = 1;
            break;
        }
    }
    Py_DECREF(two);
    Py_DECREF(one);
    Py_DECREF(b);
    Py_DECREF(a);
    return Py_FinalizeEx() < 0 || bad;
}
