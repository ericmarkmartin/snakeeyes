#define Py_LIMITED_API 0x030D0000
#include <Python.h>

/* Parentheses call the exported functions even when Python.h also
   defines a forwarding macro. */
PyObject *client_new(PyMethodDef *receiver, PyObject *value)
{
    return (PyCFunction_New)(receiver, value);
}

PyObject *client_extended(PyMethodDef *receiver, PyObject *key, PyObject *value)
{
    return (PyCFunction_NewEx)(receiver, key, value);
}

PyObject *client_method(PyMethodDef *def, PyObject *self, PyObject *module, PyTypeObject *cls)
{
    return PyCMethod_New(def, self, module, cls);
}

PyObject *client_macro(PyMethodDef *receiver, PyObject *value)
{
    return PyCFunction_New(receiver, value);
}

PyObject *client_macro_ex(PyMethodDef *receiver, PyObject *key, PyObject *value)
{
    return PyCFunction_NewEx(receiver, key, value);
}

int client_flags(PyObject *receiver)
{
    return PyCFunction_GetFlags(receiver);
}

PyCFunction client_code(PyObject *receiver)
{
    return PyCFunction_GetFunction(receiver);
}

PyObject *client_self(PyObject *receiver)
{
    return PyCFunction_GetSelf(receiver);
}

/* Requires a known METH_O definition and the corresponding callback proof. */
PyObject *client_direct(PyObject *receiver, PyObject *value)
{
    PyCFunction code = PyCFunction_GetFunction(receiver);
    PyObject *self = PyCFunction_GetSelf(receiver);
    return code(self, value);
}

PyObject *client_echo(PyObject *receiver, PyObject *value)
{
    Py_IncRef(value);
    return value;
}

/* A second METH_O body reenters the interpreter. On success it passes
   through the owned result. On failure it leaves the exception set. */
PyObject *client_relay(PyObject *receiver, PyObject *callback)
{
    return PyObject_CallNoArgs(callback);
}
