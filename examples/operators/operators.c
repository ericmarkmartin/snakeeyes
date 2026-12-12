#define Py_LIMITED_API 0x030D0000
#include <Python.h>

PyObject *client_Add(PyObject *receiver, PyObject *value)
{
    return PyNumber_Add(receiver, value);
}

PyObject *client_Subtract(PyObject *receiver, PyObject *value)
{
    return PyNumber_Subtract(receiver, value);
}

PyObject *client_Multiply(PyObject *receiver, PyObject *value)
{
    return PyNumber_Multiply(receiver, value);
}

PyObject *client_MatrixMultiply(PyObject *receiver, PyObject *value)
{
    return PyNumber_MatrixMultiply(receiver, value);
}

PyObject *client_FloorDivide(PyObject *receiver, PyObject *value)
{
    return PyNumber_FloorDivide(receiver, value);
}

PyObject *client_TrueDivide(PyObject *receiver, PyObject *value)
{
    return PyNumber_TrueDivide(receiver, value);
}

PyObject *client_Remainder(PyObject *receiver, PyObject *value)
{
    return PyNumber_Remainder(receiver, value);
}

PyObject *client_Lshift(PyObject *receiver, PyObject *value)
{
    return PyNumber_Lshift(receiver, value);
}

PyObject *client_Rshift(PyObject *receiver, PyObject *value)
{
    return PyNumber_Rshift(receiver, value);
}

PyObject *client_And(PyObject *receiver, PyObject *value)
{
    return PyNumber_And(receiver, value);
}

PyObject *client_Xor(PyObject *receiver, PyObject *value)
{
    return PyNumber_Xor(receiver, value);
}

PyObject *client_Or(PyObject *receiver, PyObject *value)
{
    return PyNumber_Or(receiver, value);
}

PyObject *client_InPlaceAdd(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceAdd(receiver, value);
}

PyObject *client_InPlaceSubtract(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceSubtract(receiver, value);
}

PyObject *client_InPlaceMultiply(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceMultiply(receiver, value);
}

PyObject *client_InPlaceMatrixMultiply(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceMatrixMultiply(receiver, value);
}

PyObject *client_InPlaceFloorDivide(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceFloorDivide(receiver, value);
}

PyObject *client_InPlaceTrueDivide(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceTrueDivide(receiver, value);
}

PyObject *client_InPlaceRemainder(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceRemainder(receiver, value);
}

PyObject *client_InPlaceLshift(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceLshift(receiver, value);
}

PyObject *client_InPlaceRshift(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceRshift(receiver, value);
}

PyObject *client_InPlaceAnd(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceAnd(receiver, value);
}

PyObject *client_InPlaceXor(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceXor(receiver, value);
}

PyObject *client_InPlaceOr(PyObject *receiver, PyObject *value)
{
    return PyNumber_InPlaceOr(receiver, value);
}

PyObject *client_Divmod(PyObject *receiver, PyObject *value)
{
    return PyNumber_Divmod(receiver, value);
}

PyObject *client_power(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyNumber_Power(receiver, key, value);
}

PyObject *client_ipower(PyObject *receiver, PyObject *key, PyObject *value)
{
    return PyNumber_InPlacePower(receiver, key, value);
}
