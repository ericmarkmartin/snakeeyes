/* CPython-only: observe PyErr_Occurred at the release of an index
   temporary. Each call creates an int subclass with no other owner. */
#include <Python.h>

int client_scalar(PyObject *, const char *, int *);
int client_pair(PyObject *, const char *, int *, Py_ssize_t *);
int client_words(PyObject *, const char *, unsigned int *, long *,
                 unsigned long *, long long *, unsigned long long *);

static int releases;
static PyObject *seen_error;
static PyObject *payload;

static void observe_drop(PyObject *value)
{
    ++releases;
    seen_error = PyErr_Occurred();
    PyLong_Type.tp_dealloc(value);
}

static PyTypeObject temporary_type = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "scalar_probe.Temporary",
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_dealloc = observe_drop,
};

static PyObject *make_index(PyObject *self)
{
    return PyObject_CallOneArg((PyObject *)&temporary_type, payload);
}

static PyNumberMethods methods = {.nb_index = make_index};
static PyTypeObject source_type = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "scalar_probe.Source",
    .tp_basicsize = sizeof(PyObject),
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_as_number = &methods,
    .tp_new = PyType_GenericNew,
};

static int check(PyObject *x, const char *format, int overflows, int error_at_drop)
{
    PyObject *args;
    if (*format == 'i')
        args = Py_BuildValue("(O)", x);
    else if (*format == 'I' && format[2] == 'k')
        args = Py_BuildValue("(iiiO)", 0, 0, 0, x);
    else
        args = Py_BuildValue("(iO)", 0, x);
    if (!args)
        return 1;
    int i = 5;
    Py_ssize_t n = 5;
    unsigned int bits = 5;
    long l = 5;
    unsigned long k = 5;
    long long wide = 5;
    unsigned long long full = 5;
    releases = 0;
    seen_error = NULL;
    int ok;
    long long result;
    if (*format == 'i') {
        ok = client_scalar(args, format, &i);
        result = i;
    }
    else if (*format == 'p') {
        ok = client_pair(args, format, &i, &n);
        result = n;
    }
    else {
        ok = client_words(args, format, &bits, &l, &k, &wide, &full);
        result = format[2] == 'k' ? wide : l;
    }
    int bad = ok != !overflows || result != (overflows ? 5 : -1)
              || releases != 1
              || seen_error != (error_at_drop ? PyExc_OverflowError : NULL)
              || PyErr_Occurred() != (overflows ? PyExc_OverflowError : NULL);
    PyErr_Clear();
    Py_DECREF(args);
    if (bad)
        fprintf(stderr, "index release mismatch for %s (overflow %d)\n", format, overflows);
    return bad;
}

int main(void)
{
    Py_Initialize();
    temporary_type.tp_base = &PyLong_Type;
    if (PyType_Ready(&temporary_type) < 0 || PyType_Ready(&source_type) < 0 ||
        PyRun_SimpleString("import warnings\nwarnings.simplefilter('ignore', DeprecationWarning)") < 0)
        return 1;
    PyObject *source = PyObject_CallNoArgs((PyObject *)&source_type);
    if (!source)
        return 2;
    int failed = 0;
    for (int overflow = 0; overflow <= 1; overflow++) {
        payload = PyLong_FromString(overflow ? "18446744073709551616" : "-1", NULL, 10);
        if (!payload)
            return 3;
        failed |= check(source, "i", overflow, 0);
        failed |= check(source, "Il|kLK", overflow, 0);
        failed |= check(source, "IlkL|K", overflow, overflow);
        failed |= check(source, "pn", overflow, overflow);
        Py_CLEAR(payload);
    }
    Py_DECREF(source);
    if (Py_FinalizeEx() < 0)
        return 4;
    return failed;
}
