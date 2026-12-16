/* The method can fail before va_start. Check ownership independently
   of the Python exception class on each side of that decision. */
#include <Python.h>

extern PyObject *client_named(PyObject *, const char *, const char *, PyObject *);
extern PyObject *client_format(PyObject *, const char *, PyObject *);

static int check(PyObject *obj, const char *name, PyObject *error, int read)
{
    PyObject *x = PyList_New(0);
    if (!x)
        return 0;
    Py_ssize_t initial = Py_REFCNT(x);
    PyObject *result = name ? client_named(obj, name, "N", Py_NewRef(x))
                            : client_format(obj, "N", Py_NewRef(x));
    Py_ssize_t extra = Py_REFCNT(x) - initial;
    int status = error ? result == NULL && PyErr_ExceptionMatches(error)
                       : result != NULL && !PyErr_Occurred();
    PyErr_Clear();
    Py_XDECREF(result);
    if (extra == 1)
        Py_DecRef(x);
    Py_DecRef(x);
    return status && extra == !read;
}

extern PyObject *client_six(PyObject *);
extern PyObject *client_method_five(PyObject *, PyObject *);

/* Isolated CPython check. The method route reserves either five
   words locally or six on the heap depending on receiver forwarding. */
enum route { FUNCTION, BOUND, UNBOUND };
enum outcome { SUCCESS, NO_SPACE, BODY_ERROR };

static PyMemAllocatorEx saved;
static enum route route;
static enum outcome outcome;
static PyObject *expected;
static void *area;
static int requests, entries, releases;

static void *reserve_words(void *context, size_t size)
{
    if (size != 6 * sizeof(PyObject *) || ++requests > 1)
        return saved.malloc(context, size);
    if (outcome == NO_SPACE)
        return NULL;
    area = saved.malloc(context, size);
    return area;
}

static void release_words(void *context, void *block)
{
    if (area && block == area) {
        releases++;
        area = NULL;
    }
    saved.free(context, block);
}

static PyObject *visit(PyObject *self, PyObject *args)
{
    ++entries;
    int count = route == FUNCTION ? 6 : 5;
    if ((route == UNBOUND && self != expected) || (area != NULL) != (route != BOUND) ||
        PyTuple_Size(args) != count)
        return PyErr_Format(PyExc_AssertionError, "wrong vector frame");
    for (int i = 0; i < count; ++i)
        if (PyTuple_GetItem(args, i) != expected)
            return PyErr_Format(PyExc_AssertionError, "lost alias");
    if (outcome == BODY_ERROR) {
        PyErr_SetNone(PyExc_ValueError);
        return NULL;
    }
    return Py_NewRef(expected);
}

static PyMethodDef visitors[] = {
    {"run", visit, METH_VARARGS, NULL},
    {NULL, NULL, 0, NULL}
};

static PyType_Slot slots[] = {
    {Py_tp_methods, visitors},
    {Py_tp_new, PyType_GenericNew},
    {0, NULL}
};
static PyType_Spec spec = {
    "example.Runner", sizeof(PyObject), 0, Py_TPFLAGS_DEFAULT, slots
};

static int attempt(enum route path, enum outcome mode, PyObject *x, PyObject *name)
{
    route = path;
    outcome = mode;
    expected = x;
    area = NULL;
    requests = entries = releases = 0;
    Py_ssize_t start = Py_REFCNT(x);
    PyMemAllocatorEx hook = saved;
    hook.malloc = reserve_words;
    hook.free = release_words;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &hook);
    PyObject *result = path == FUNCTION ? client_six(x) : client_method_five(x, name);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &saved);
    int heap = path != BOUND;
    int early = mode == NO_SPACE && heap;
    int fails = early || mode == BODY_ERROR;
    int ok = requests == heap && releases == (heap && !early) && entries == !early && !area;
    if (fails)
        ok = ok && !result && PyErr_ExceptionMatches(early ? PyExc_MemoryError : PyExc_ValueError);
    else
        ok = ok && result == x && !PyErr_Occurred();
    PyErr_Clear();
    Py_XDECREF(result);
    expected = NULL;
    return ok && Py_REFCNT(x) == start;
}

static int vectors(void)
{
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &saved);
    PyObject *fn = PyCFunction_New(&visitors[0], NULL);
    PyObject *module = PyModule_New("example");
    PyObject *cls = PyType_FromSpec(&spec);
    PyObject *instance = cls ? PyObject_CallNoArgs(cls) : NULL;
    PyObject *name = PyUnicode_InternFromString("run");
    int ok = fn && module && instance && name && PyModule_AddObjectRef(module, "run", fn) == 0;
    for (int mode = SUCCESS; ok && mode <= BODY_ERROR; ++mode)
        ok = attempt(FUNCTION, mode, fn, name)
             && attempt(BOUND, mode, module, name)
             && attempt(UNBOUND, mode, instance, name);
    Py_XDECREF(name);
    Py_XDECREF(instance);
    Py_XDECREF(cls);
    Py_XDECREF(module);
    Py_XDECREF(fn);
    return ok;
}

int main(void)
{
    Py_Initialize();
    PyObject *obj = PyList_New(0);
    int ok = obj && check(obj, "missing", PyExc_AttributeError, 0)
                 && check(obj, "__doc__", PyExc_TypeError, 0)
                 && check(obj, "count", NULL, 1)
                 && check(obj, "index", PyExc_ValueError, 1)
                 && check(obj, NULL, PyExc_TypeError, 1)
                 && vectors();
    Py_XDECREF(obj);
    return Py_FinalizeEx() < 0 ? 2 : !ok;
}
