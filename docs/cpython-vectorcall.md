# CPython vectorcall dispatch

[VectorClients](../implementations/cpython/VectorClients.v) and
[VectorMethodClients](../implementations/cpython/VectorMethodClients.v)
link four generated [vectorcall clients](../examples/vectorcall) to
`PyObject_Vectorcall` and `PyObject_VectorcallMethod`. The two forwarding
clients satisfy the full [C binding](../theories/CAPI/VectorCall.v).
The other two build a one-element array on the stack for a direct call
and a method call with only a receiver. All four support exceptions.

## Finding and calling the implementation

[VectorFunction](../implementations/cpython/VectorFunction.v) proves
`PyVectorcall_Function` and its inline helper. The helper reads the
object's class, tests bit 11 of `tp_flags` and, when set, reads
`tp_vectorcall_offset` and copies a function pointer out of that instance.
Even a type supporting vectorcall can have instances with a null pointer.
[VectorBuiltin](../implementations/cpython/VectorBuiltin.v) connects
this to the storage produced by the built-in function constructor.
The pointer is at byte 48 and is null for both variable-argument
conventions.

The dispatcher returns every field loan before invoking user code.
[VectorBridge](../implementations/cpython/VectorBridge.v) requires
a runtime relation between the pointer read and the model's call route.
The `vector_callbacks` obligation covers the selected function with the
original encoded count, positional and keyword values, name tuple and any
writable prefix. The `vector_fallback` obligation covers
`_PyObject_MakeTpCall` on a null target. That helper gets the masked
positional count from the verified `_PyVectorcall_NARGS` and no permission
to access a scratch slot. Both calls return the argument resources and
either an owned result with a clear indicator or null with a pending
exception. Their effects can change the runtime state.

On the direct path the extracted `_Py_CheckFunctionResult` reads the
thread's exception indicator and returns the original result.
[CheckCall.wps_check_edge](../implementations/cpython/CheckCall.v)
proves which branch all four result and indicator combinations reach.
The complete return proof requires a callback obeying the result
protocol. The two inconsistent combinations reach diagnostic code
outside that theorem.

The [mixed execution proof](interop.md#suspending-inside-the-vectorcall-dispatcher)
runs the generated dispatcher inside a nested Python and C call chain.
The [reader example](interop.md#reading-the-slot-on-the-mixed-stack)
runs the generated slot lookup, including the copy from the instance.
The [physical reader](interop.md#publishing-a-python-exception-to-c)
starts with a clear thread field in all three layouts. If the Python
operation raises, the generated public setter uses TLS and stores
the exception before C resumes. On the direct route the generated
result checker reads either a clear field or the stored exception
and its type. The arbitrary-depth
chain imports slot lookup and can install the generated count helper,
result checker, TLS lookup and exception readers.

### A count helper with a live caller

[VectorCount.v](../implementations/cpython/VectorCount.v) proves the
exact word returned by `_PyVectorcall_NARGS`. The bitwise operation
removes any pointer provenance on the input bytes before the cast.
The public numeric specification follows from the word theorem.

[MaskAdequacy.v](../implementations/cpython/MaskAdequacy.v)
uses [NativeFraming.v](../theories/CAPI/NativeFraming.v) to keep all
preexisting cells and allocation records outside the helper's proof.
This works for any decoded `size_t` and any valid heap.
[NativeGrowth.v](../theories/CAPI/NativeGrowth.v) permits the allocation
map to grow while callers are suspended.

[MaskArithmetic.v](../implementations/cpython/MaskArithmetic.v) also
builds an actual zero-count execution. The checked evaluator handles
the arithmetic between the argument load and return.
[NativeTemporary.v](../theories/CAPI/NativeTemporary.v) shows how to
reuse the argument slot's address while retaining its retired identity.
[MaskWP.v](../implementations/cpython/MaskWP.v) and
[MaskCall.v](../implementations/cpython/MaskCall.v) put the helper back
into the dispatcher before the call to `_PyObject_MakeTpCall`.
[The comparison theorem](interop.md#installing-the-vector-count-helper)
uses the same stack of Python and native callbacks for both tables.

## Method arguments

[VectorMethod](../implementations/cpython/VectorMethod.v) reads the
receiver from the first cell, initializes the target to null and calls
`_PyObject_GetMethod`. That lookup is an external obligation. It can
raise or return an owned callable and a binding flag. Lookup can run
user code. [VectorMethodStable](../implementations/cpython/VectorMethodStable.v)
derives validity in the new state from liveness of the borrowed inputs
and preservation of a surviving keyword tuple and its string keys.

* An unbound descriptor receives the receiver and remaining arguments.
  The dispatcher clears the high bit and gives the callee read access to
  the receiver cell.
* A bound callable skips the receiver. Advancing the pointer is valid
  even for an otherwise empty list. Subtracting one from the encoded
  count preserves the high bit. Only a set bit permits using the skipped
  cell as scratch. The callback must restore that cell on either exit.

[MethodCleanup](../implementations/cpython/MethodCleanup.v) proves the
shared final sequence in this body and the rich comparison slot. The
code saves the callback's result, releases the temporary callable and
returns the saved value. Release may finalize the callable and update
the heap. It must preserve a pending callback exception.

## Counted heap and clients

[VectorMethodCounts](../implementations/cpython/VectorMethodCounts.v)
instantiates the dispatcher with counted roots, class cells and a
thread-local exception indicator. The linker supplies the remaining
class and instance fields, callback and fallback contracts, method lookup,
and last-reference deallocation. The verified decrement uses the
[checked immortal-bit specialization](reference-counts.md).
The [comparison implementation](cpython-comparison.md) can use the same
dispatcher.

[VectorNoArgs](../implementations/cpython/VectorNoArgs.v) proves
`PyObject_CallNoArgs` and the generated `client_noargs`. The pure
`noargs_agreement` premise connects the positional empty list to the
call model's absent tuple and dictionary.
[VectorInvokeError](../implementations/cpython/VectorInvokeError.v)
links `client_invoke_error` to that body, `Py_DecRef` and
`PyErr_Occurred`. It tracks the same counted heap and thread from
the callback through result disposal to the final indicator read.

[VectorOneArg](../implementations/cpython/VectorOneArg.v) proves the
additional `PyObject_CallOneArg` implementation. CPython initializes the
second word of a two-word array and passes its address with the high
bit set. The first word can contain arbitrary uninitialized bytes.
The direct callback's `onearg_callbacks` contract lends that raw word
and requires the bytes back unchanged, along with a read share of the
argument. The fallback takes the ordinary single-argument vector.
No proof assumes that the scratch word initially decodes to a pointer.

## Calling a newly constructed C function

[BuiltinVector](../implementations/cpython/BuiltinVector.v) proves both
`cfunction_vectorcall_O` and `cfunction_vectorcall_NOARGS` for a null
keyword tuple and the matching positional count. Both extract the count
regardless of its high bit and enter the recursion guard. On success the
code reads `ml_meth` from the registered method definition and obtains
the receiver through `PyCFunction_GET_SELF`. Static methods get null.
The second argument is the first array element for `METH_O` and null for
`METH_NOARGS`. The recursion token has to be returned on both callback
success and callback failure. A rejected guard bypasses the callback.

[BuiltinEchoRoundtrip](../implementations/cpython/BuiltinEchoRoundtrip.v)
starts with the C method definition and a generated constructor client.
It proves that after successful `PyCMethod_New`, the exact returned
pointer can be called in either of two ways.

* `wp_create_client_echo` uses the Stable ABI [client_one](../examples/vectorcall/vectorcall.c)
  and `PyObject_Vectorcall` with the high bit clear.
* `wp_create_vector_echo` uses the native `PyObject_CallOneArg` with the
  high bit set. The wrapper retains the uninitialized scratch word
  because this particular slot never accesses it.

[BuiltinEcho](../implementations/cpython/BuiltinEcho.v) connects the
constructor's selected slot to the generated
[client_echo](../examples/c_functions/c_functions.c) and the extracted
`Py_IncRef`. A successful call returns the argument pointer with one new
root in the counted heap. Allocation failure and rejection by the
recursion guard produce a pending exception. The latter preserves the
new function object. The two `_once` lemmas admit single-use storage.

[BuiltinEchoEntries](../implementations/cpython/BuiltinEchoEntries.v)
links the code and supplies thread and indicator access for a concrete
thread layout. The caller supplies the class layout, storage and GC
tracking, the copy contract, recursion entry and exit, and a registered
method whose code pointer names the generated echo body. A successful
guard preserves the function table and object heap. Its recursion state
can change in the nested runtime.

## Repeated calls and allocation

[BuiltinRepeat](../implementations/cpython/BuiltinRepeat.v) proves a
stronger result for a known nonnegative C recursion budget.
`wp_repeat_echo` permits any finite sequence of calls to the same
function with the same argument. After each call the exact argument
pointer comes back, the recursion count returns to its initial value
and the exception indicator is clear. Each call adds one logical root.
The physical counter follows the [saturating reference model](reference-counts.md).
`callable_function` retains the precise type, vectorcall word and method
definition for another call. The proof uses the
[actual recursion helpers](cpython-recursion.md) on the in-budget path.

[BuiltinRepeatClient](../implementations/cpython/BuiltinRepeatClient.v)
connects this sequence to the constructor. Its continuation represents
a sequence of Caesium calls to the generated client or the native
wrapper. It makes no claim about a separately compiled C loop.

[ReserveRepeat](../implementations/cpython/ReserveRepeat.v) supplies
the one-use storage and GC tracking for that theorem.
`wp_create_repeat_reserved` starts with the
[constructor reserve](../implementations/cpython/ReserveConstructor.v).
The proof splits the actual `tp_flags` field between allocation and
dispatch. It borrows the same thread pointer and indicator checked by
the memory-error path. Allocation failure returns the selected
preallocated exception and issues no calls. Success restores the updated
GC generation after the last call. Both paths return the C budget and
the literal loan. The allocator callback, the eight-byte copy contract,
the heap layout and the listed function entries remain linker obligations.

## A library model for the copy

[MemCopyModel](../implementations/cpython/MemCopyModel.v)
provides a separate Caesium implementation of the external copy.
`wp_memcpy_bytes` proves its byte loop for any length representable in
`size_t`, given disjoint source and destination spans. It preserves each
raw byte, including provenance and poison, and the original fraction of
the source. Zero-length spans require valid allocation pointers.

[VectorCopyModel](../implementations/cpython/VectorCopyModel.v)
instantiates `copy_word` at eight bytes. In
`wp_create_repeat_model` the direct dispatch and callback paths now
require concrete function entries, with that model linked at the
`memcpy` symbol. This is a handwritten model of a library operation.
The proof does not verify a platform libc or a compiler's substitution
of a copy intrinsic.

## Extraction boundary

The `vectorcall` and `checkcall` modes of
[generate-cpython-runtime](../scripts/generate-cpython-runtime) use
the pinned `Objects/call.c` and inline definitions from its headers.
They remove checked no-ops, check declarations and validate the projected
type layout and flag constants. The proof assumes an eight-byte
`memcpy` contract preserving the exact source share and copying its
bytes into a local without requiring a typed source lvalue.

The checker uses four named literal addresses and fixed-arity calls for
the diagnostic formatters. The generator verifies the original variadic
declarations, checks each call site, keeps the `%R` object pointer and
`%s` string pointer types distinct and compares native object bytes on
the pinned build. `CheckCallCode.v` records the source before adaptation.
The Rocq theorem concerns the translated form. It leaves formatting
internals and variadic semantics open.

The `builtinvector` mode imports the two static slots and their keyword
and recursion helpers from `Objects/methodobject.c`. It spells the two
scalar truth tests in the short-circuit keyword guard as explicit
comparisons against null and zero for RefinedC. It checks this exact
replacement and two fixed-arity forms of `_PyErr_Format` against the
native object bytes, retaining both static slots in each comparison.
`BuiltinVectorCode.v` also records the original source. These checks do
not prove the general semantics of variadic calls.
