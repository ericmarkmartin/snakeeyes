# Building Python values

## Object arguments

The [C clients](../examples/build_value/build_value.c) cover a flat sequence
of `O`, `S` and `N` units, optionally enclosed in one pair of parentheses.
For instance, the following formats give different results.

| Format | Success result | Client obligation |
| --- | --- | --- |
| Empty | Python `None` | No arguments |
| `()` | Empty tuple | No arguments |
| `O` or `S` | New reference to the input | Lend a live reference |
| `N` | The transferred reference | Give up one strong reference |
| `(O)` | A singleton containing the input | Lend a live reference |
| `ON` or `(ON)` | Pair | Lend the first input and transfer the second |

The [format check](../theories/Runtime/BuildFormat.v) recognizes the
pinned implementation's `S` alias for `O` and ignores spaces, tabs,
commas and colons in these flat formats. A uniqueness proof determines
the grouping and ownership of every input from the accepted bytes.
The [C contracts](../theories/CAPI/BuildFormat.v) return the original
bytes. They imply the canonical contracts for both direct and copied
argument lists, including a single null input. This normalization only
applies to flat object formats. For instance, it rejects `O&`.

The [runtime relation](../theories/Runtime/BuildValue.v) describes
grouping and ownership without using C pointers or cursors. The
[Iris contract](../theories/Iris/BuildValue.v) permits one loan to
justify repeated `O` positions. Repeated `N` positions each require a
root. The `build_group` proof uses [tuple publication](tuple-pack.md)
and discharges the transferred roots after installing the tuple edges.

A single ungrouped C null argument has a separate rule. It propagates a
pending exception unchanged or reports a system error if none was set.
This differs from passing a live reference to Python `None`.

## Allocation failure

CPython still processes the remaining arguments to collect the transferred
references if tuple creation fails. Its
[`do_ignore` helper](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L106-L130)
tries to allocate a temporary tuple. In the ordinary immediate destruction
case, that tuple releases its elements in reverse order. If the temporary
allocation also fails the helper drops each argument immediately in forward
order. The second failure can change the pending exception. The contract
represents the temporary allocation by a relation on worlds and errors.
Each release can have effects. A separate release does not run for an
`O` position whose temporary increment is balanced while its input is live.

The `disposal_order` theorem gives both orders for `NN`. A
[CPython-only probe](../examples/build_value/probe.c) forces one or both
allocations to fail and observes the destruction order with two capsules.
The probe runs in a separate process with full headers. The
[ordinary native checks](../examples/build_value/check_build_value.py)
exercise aliasing, reference counts, empty formats and exceptions.

## Entry points

[`Py_BuildValue`](../examples/build_value/Proof.v) uses the
[checked variadic projection](variadic.md) at arities zero, one and two.
`Py_VaBuildValue` forwards an existing cursor. On this pinned implementation
[`va_build_value`](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L507-L531)
works on a copy. The V contract returns the cursor active. Reading the
same pointer bits again requires separate evidence for any associated
ownership. The native observer calls the V wrapper twice on the same
cursor with retained inputs.

## Scalar inputs

The [scalar model](../theories/Runtime/BuildScalar.v) specifies the value
[CPython reads](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L258-L455)
after variadic promotions on this target. The [C clients](../examples/build_scalar/build_scalar.c)
keep the six C parameter types distinct, including `long` and `long long`.

| Format | Argument type on this target | Success result |
| --- | --- | --- |
| `b`, `B`, `h`, `i` | `int` | Integer equal to the entire promoted input |
| `H`, `I` | `unsigned int` | Unsigned input as a Python integer |
| `n`, `l` | `long` | Signed input as a Python integer |
| `k` | `unsigned long` | Unsigned input as a Python integer |
| `L`, `K` | Signed or unsigned `long long`, respectively | Exact Python integer |
| `c` | `int` | A one-byte object containing the low eight bits |
| `C` | `int` | A single Unicode code point, including a possible surrogate |

The [round trip](../examples/build_scalar/Proof.v) builds an integer,
extracts it with `PyLong_AsInt`, releases the temporary and returns the
saved C value. The theorem `wp_minus_one` distinguishes successful
extraction of −1 from a construction failure. Only the latter leaves an
exception pending.

## Strings

The [string model](../theories/Runtime/BuildStrings.v) covers UTF-8
(`s`, `z` and the pinned `U` alias), raw bytes (`y`) and wide text (`u`).
All five accept a null pointer as Python `None`. A `#` suffix consumes
a following `Py_ssize_t` even when the pointer is null. A nonnegative
count selects that many source units, including embedded zeroes. An
absent or negative count scans to the first terminator. This profile
requires the scanned count to fit. The C binding checks the target's
four-byte signed `wchar_t` layout and keeps the source memory on loan.

The [string client proof](../examples/build_strings/Proof.v) derives the
exact text from a counted UTF-8 input. The runtime proves failure for
undecodable input under a strict handler. The [cursor proofs](../examples/build_value/Inputs.v)
reuse the same typed inputs for `Py_VaBuildValue`. The native tests
call the wrapper twice with the same cursor, including a null string
followed by a count.

## Converters

For a single `O&` unit the caller supplies a function with type
`PyObject *(*)(void *)` and a context pointer. The
[pinned implementation](https://github.com/python/cpython/blob/v3.13.15/Python/modsupport.c#L426-L438)
also handles `S&` and `N&` this way. In particular, `N&` does not
imply a transfer of a reference to the context.

The [Iris rule](../theories/Iris/BuildConverter.v) takes a proof of one
call with this context. The caller can lend, consume or update resources
in the callback. The theorem `preserve_reference` transfers the callback's
owned result to the outer call. The upper layer requires a well-behaved
callback to infer a new reference or a pending exception. The
[C binding](../theories/CAPI/BuildConverter.v) also exposes the exact
value returned.

The [generated client](../examples/build_converter/Proof.v) supplies a
function pointer to a second generated function that calls `Py_NewRef`.
The proof recovers the caller's original reference and a new one with
the same address. A [native observer](../examples/build_converter/inspect.c)
counts invocations, including a failure on the second use of one copied
cursor. Mutations of the context survive a failed call.

The scalar, string and converter contracts above each cover one
top-level unit. [Group construction](build-groups.md) composes individual
jobs and accounts for the remaining callbacks on a failure.
