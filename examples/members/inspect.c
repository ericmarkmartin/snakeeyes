#define Py_LIMITED_API 0x030D0000
#include <Python.h>
#include <limits.h>
#include <stddef.h>

_Static_assert(CHAR_BIT == 8 && CHAR_MIN == -128 && sizeof(short) == 2 &&
               sizeof(int) == 4 && sizeof(long) == 8 && sizeof(long long) == 8 &&
               sizeof(Py_ssize_t) == 8 && sizeof(float) == 4 && sizeof(double) == 8,
               "member width profile");
_Static_assert(Py_T_SHORT == 0 && Py_T_INT == 1 && Py_T_LONG == 2 &&
               Py_T_FLOAT == 3 && Py_T_DOUBLE == 4 && Py_T_STRING == 5 &&
               _Py_T_OBJECT == 6 && Py_T_CHAR == 7 && Py_T_BYTE == 8 &&
               Py_T_UBYTE == 9 && Py_T_USHORT == 10 && Py_T_UINT == 11 &&
               Py_T_ULONG == 12 && Py_T_STRING_INPLACE == 13 && Py_T_BOOL == 14 &&
               Py_T_OBJECT_EX == 16 && Py_T_LONGLONG == 17 &&
               Py_T_ULONGLONG == 18 && Py_T_PYSSIZET == 19 && _Py_T_NONE == 20,
               "member codes");

/* The missing-value error for an object slot needs the type of the
   receiver. Exercise this on an actual object with fresh zeroed slots. */
typedef struct {
    PyObject_HEAD
    PyObject *value;
} Record;

PyObject *inspect_record(void)
{
    static PyType_Slot slots[] = {{Py_tp_new, PyType_GenericNew}, {0, NULL}};
    static PyType_Spec spec = {"test.Record", sizeof(Record), 0, Py_TPFLAGS_DEFAULT, slots};
    return PyType_FromSpec(&spec);
}

#define SCALAR(t) [t] = {"value", t, 0, 0, NULL}
static PyMemberDef members[] = {
    SCALAR(Py_T_SHORT), SCALAR(Py_T_INT), SCALAR(Py_T_LONG),
    SCALAR(Py_T_FLOAT), SCALAR(Py_T_DOUBLE), SCALAR(Py_T_STRING),
    [_Py_T_OBJECT] = {"value", _Py_T_OBJECT, offsetof(Record, value), 0, NULL},
    SCALAR(Py_T_CHAR), SCALAR(Py_T_BYTE), SCALAR(Py_T_UBYTE),
    SCALAR(Py_T_USHORT), SCALAR(Py_T_UINT), SCALAR(Py_T_ULONG),
    SCALAR(Py_T_STRING_INPLACE), SCALAR(Py_T_BOOL), SCALAR(15),
    [Py_T_OBJECT_EX] = {"value", Py_T_OBJECT_EX, offsetof(Record, value), 0, NULL},
    SCALAR(Py_T_LONGLONG), SCALAR(Py_T_ULONGLONG),
    SCALAR(Py_T_PYSSIZET), SCALAR(_Py_T_NONE),
    [21] = {"value", Py_T_LONG, 0, Py_READONLY, NULL},
    [22] = {"value", Py_T_LONG, 0, Py_READONLY | Py_RELATIVE_OFFSET, NULL}
};

PyMemberDef *inspect_member(unsigned i)
{
    return &members[i];
}
