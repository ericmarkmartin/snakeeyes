# Variadic calls with a known argument list

A C call can supply more arguments than a variadic declaration lists.
The pinned RefinedC frontend fails on such calls. In Caesium a particular
function table entry also has one fixed arity, as shown by
[`call_arity`](../theories/CAPI/Forward.v). The model therefore gives
each checked signature a separate entry. The C client, Python headers and installed RefinedC remain unchanged
in the native build.

## Generating a client

The source contains a line for each call shape after
`#include <Python.h>`. Only the extra argument types go in parentheses.
For example, these declarations describe the two calls in
[the audit client](../examples/audit/audit.c).

```c
// snakeeyes-variadic PySys_Audit()
// snakeeyes-variadic PySys_Audit(PyObject *)
```

[`project-varargs.py`](../scripts/project-varargs.py) runs during
[`generate-length`](../scripts/generate-length). It checks the fixed prefix
and return type against the native variadic declaration using C11
`_Generic`. For each call it checks the type of every extra expression
in an unevaluated context. The accepted types require no default argument
promotions. An integer literal zero, a `void *` and a `PyObject *` are
distinct here, even when all three denote a null pointer after conversion.

For the three direct `PyArg_Parse*` functions, the profile name
`converter` stands for `int (*)(PyObject *, void *)`. The native check
tests that exact pointer type. The [converter clients](parse-args.md#converters-and-cleanup)
use it with the following `void *` context.

The projection inserts fixed declarations and a macro that selects one by
arity. For the receiver and format parameters plus one additional object,
the resulting import is `snakeeyes_va_PySys_Audit_1`. The checker compares
preprocessed client tokens before and after this selection, reversing
only the new callee names. It rejects unused profiles and calls that
bypass the projection. [Regression checks](../scripts/check-varargs.py)
cover all supported fixed prefixes and deliberately mismatched calls.

### Several signatures with the same argument count

When two extra arguments have different C types at the same position,
the client can name a signature at the point it starts using it.

```c
// snakeeyes-variadic Py_BuildValue(long) as native_long
PyObject *from_long(const char *fmt, long n) { return Py_BuildValue(fmt, n); }

// snakeeyes-variadic Py_BuildValue(long long) as wider
PyObject *from_ll(const char *fmt, long long n) { return Py_BuildValue(fmt, n); }
```

Each named region lasts until the next marker for that function. This
keeps every import monomorphic and checks each extra expression against
its selected signature, including equal-width types such as these.
All markers for one function must use the same selection scheme.
A call before the first named region fails the token comparison.
For value-building calls, `builder` stands for `PyObject *(*)(void *)`.

## What the proof establishes

The generated-body proof discharges the call's contract for this shape.
The contract must still check that the count, format, sentinel and
ownership obligations agree with its arguments. A typed call can use
an incompatible format. A proof about one format establishes no
property about other formats.

The native examples call the real variadic functions. They are checked
against the Stable ABI manifest. The synthetic imports exist only in
the translated code. Connecting a fixed Caesium entry to a native
variadic implementation still requires a calling convention and linking
argument. In particular no proof equates a call through a C function
pointer of incompatible type with the variadic call. The projection
never uses such a cast.

## Forwarding an existing argument list

On the supported SysV x86-64 target, `va_list` is a one-element array.
In parameter position it adjusts to a pointer to the element. The generator
checks that adjustment with the native compiler, together with the
24-byte size and 8-byte alignment. The frontend's default integer
declaration would give the wrong call frame. For a client that forwards an
existing list, the generator uses a pointer to an opaque structure and
checks the preprocessed body. Each occurrence of `va_list` must declare
a final parameter passed once at the end of a direct return call to a
supported V function. Opening or copying a cursor in the translated
client is outside this profile.

[`VaList.v`](../theories/CAPI/VaList.v) distinguishes a live cursor with
an ordered list of typed arguments from one that only permits cleanup.
A live cursor with zero remaining arguments still has a different
contract from a spent cursor. The predicate owns the cursor exclusively.
The binding must relate its bytes to the register save area and overflow
storage. Permissions to the objects or strings reached through pointer
arguments are supplied separately. Each function specifies whether it
works on a private copy or consumes the caller's cursor.
