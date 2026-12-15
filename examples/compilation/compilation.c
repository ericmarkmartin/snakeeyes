#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_compile(const char *source, const char *filename, int start)
{
    return Py_CompileString(source, filename, start);
}

PyObject *client_run(const char *source, const char *filename, PyObject *globals)
{
    PyObject *code = Py_CompileString(source, filename, Py_eval_input);
    if (code) {
        PyObject *value = PyEval_EvalCode(code, globals, NULL);
        Py_DecRef(code);
        return value;
    }
    return NULL;
}
