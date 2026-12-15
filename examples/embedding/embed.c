#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <signal.h>

void client_initialize(void);
void client_initialize_ex(int);
void client_finalize(void);
int client_finalize_ex(void);
int client_initialized(void);
int client_finalizing(void);
int client_probe(void);
int client_cycle(void);
int client_repeated(void);

static int events;
static int drained;

static PyObject *observe(PyObject *self, PyObject *arg)
{
    int phase = client_probe();
    if (phase == 2 && !client_finalizing())
        events |= 1;
    if (phase == 1 && !client_initialized())
        events |= 2;
    return PyLong_FromLong(phase);
}

static void finished(void)
{
    /* After interpreter teardown. No Python calls here. */
    drained = events;
}

static PyMethodDef definition = {"observe", observe, METH_NOARGS, NULL};

static int install(void)
{
    const char *source =
        "import atexit, sys\n"
        "atexit.register(observe)\n"
        "class Output:\n"
        "    closed = False\n"
        "    def flush(self):\n"
        "        observe()\n"
        "        raise OSError('flush failed')\n"
        "sys.stdout = Output()\n"
        "sys.stderr = None\n";
    PyObject *module = PyImport_AddModule("__main__");
    PyObject *globals = module ? PyModule_GetDict(module) : NULL;
    PyObject *fn = PyCFunction_New(&definition, NULL);
    if (globals == NULL || fn == NULL || PyDict_SetItemString(globals, "observe", fn))
        return -1;
    Py_DecRef(fn);
    PyObject *code = Py_CompileString(source, "<cleanup>", Py_file_input);
    if (code == NULL)
        return -1;
    PyObject *value = PyEval_EvalCode(code, globals, globals);
    Py_DecRef(code);
    if (!value)
        return -1;
    Py_DecRef(value);
    events = drained = 0;
    return Py_AtExit(finished);
}

int main(void)
{
    if (client_probe() != 0 || client_finalize_ex() != 0 || client_finalizing())
        return 1;
    PyOS_sighandler_t sig = PyOS_getsig(SIGINT);
    client_initialize_ex(0);
    client_initialize();
    if (client_probe() != 2 || client_finalizing() || PyOS_getsig(SIGINT) != sig)
        return 2;
    if (install() != 0 || client_finalize_ex() != -1 || drained != 3)
        return 3;
    if (client_probe() != 1 || client_finalize_ex() != 0 || client_initialized())
        return 4;
    if (client_cycle() || client_probe() != 1)
        return 5;
    client_initialize();
    if (client_probe() != 2 || client_finalizing() || install() != 0)
        return 6;
    if (client_repeated() != 0 || drained != 3)
        return 7;
    client_finalize();
    return client_probe() == 1 ? 0 : 8;
}
