# Variadic calls with a known argument list

A C call can supply more arguments than a variadic declaration lists.
The pinned RefinedC frontend fails on such calls. In Caesium a particular
function table entry also has one fixed arity, as shown by
[`call_arity`](../theories/CAPI/Forward.v). The model therefore gives
each checked combination of a function and an argument count a separate
entry. The C client, Python headers and installed RefinedC remain unchanged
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

The projection inserts fixed declarations and a macro that selects one by
arity. For the receiver and format parameters plus one additional object,
the resulting import is `snakeeyes_va_PySys_Audit_1`. The checker compares
preprocessed client tokens before and after this selection, reversing
only the new callee names. It rejects unused profiles and calls that
bypass the projection. [Regression checks](../scripts/check-varargs.py)
cover all supported fixed prefixes and deliberately mismatched calls.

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
