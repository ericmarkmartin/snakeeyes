# SnakeEyes

SnakeEyes models Python 3.13 Limited API calls and verifies C clients against
their contracts in Iris. The target is CPython 3.13.15 on x86-64 Linux with the GIL.
Most operations assume an initialized interpreter, one attached thread
and a clear exception indicator on entry. Reference and exception operations can also handle
pending errors.

[Python and native calls](docs/interop.md) share a runtime-independent
call contract. A [mixed execution proof](docs/interop.md#safety-of-the-mixed-program)
follows a Palladium caller into a generated Caesium function and back
into Python. It tracks the suspended C frame, object ownership, a class
mutation and the original exception identity.
[Repeated reentry](docs/interop.md#repeated-crossings-of-the-language-boundary)
is verified at arbitrary nesting depth for two generated extensions.
[The reference count proof](docs/interop.md#nested-calls-with-a-physical-reference-count)
follows CPython's increment through any number of suspended relays
and reads the result in the object header after they return.
[The vectorcall proof](docs/interop.md#choosing-a-route-at-each-nested-call)
installs the public wrapper and internal dispatcher. When the stack
fits, this program has the same reachable results and exceptions as
the caller with Python callbacks throughout.
[The slot lookup proof](docs/interop.md#reading-the-slot-on-the-mixed-stack)
uses the receiver's actual class flags and instance bytes to route
a C call back into a Python attribute read. It covers a disabled
feature, a null slot and a populated slot.
[The Python reader](docs/interop.md#publishing-a-python-exception-to-c)
can return the name object or raise on the same C installation.
On failure it runs the generated exception setter while the C frames
are suspended. The caller keeps the original Python exception identity.
[The exception reader](docs/interop.md#reading-the-pending-exception-in-c)
follows the current thread to the exception and its class, preserving
the distinction between these two identities across nested returns.
On a failed call the [setter proof](docs/interop.md#installing-the-exception-in-c)
runs the C code that stores the exception before any caller resumes.
The [public setter](docs/interop.md#calling-the-public-setter) also
loads the current thread from its thread-local slot.

[Compiled callbacks](docs/compiled-callbacks.md) gives a worked example
of two lookups in the same machine. A descriptor can remove its class
entry and the saved fallback can reenter C. Each successful callback
returns a new root, even if it returns the original argument.
[Nested handlers](docs/compiled-callbacks.md#nested-handlers-in-a-single-native-history)
track which exception a bare `raise` sees during cleanup.
After [a C setter clears an exception's context](docs/compiled-callbacks.md#clearing-the-stored-context),
the caller can still use the original exception through a reference
returned by the getter. [Two C clients](docs/argument-swap.md) show
how moving a getter across a release can change which tuple the caller
receives. The [counted proof](docs/exception-fields.md#holding-the-getter-result-across-a-clear)
accounts for both drops. In [CPython's implementation](docs/cpython-exception-fields.md#a-nested-clear-with-a-suspended-exception),
saving the pending exception can keep the same object alive until
the caller restores it.

[Palladium](docs/palladium.md) is an experimental runtime language that
shares SnakeEyes' Iris ownership rules and size contract. Its typing
theorem proves safety of a small instruction set with callbacks. For
example, after `y = x` and a callback on `y`, the proof of `len(x)` must
account for changes to both the payload and the class's length method.
The [expression compiler](docs/palladium.md#returning-an-expression)
lowers calls and field reads in evaluation order. It can
[introduce named temporaries](docs/palladium.md#generating-a-block-from-an-expression),
[short-circuit a branch](docs/palladium.md#short-circuit-expressions)
and [bind keywords and defaults](docs/palladium.md#preparing-a-python-frame).
[A rebinding example](docs/length-specialization.md) proves when a
lookup of `len` can be specialized to size and integer construction.
Other examples retain a loaded item through a list clear and catch and
re-raise an exception through aliased locals.
[Object returns](docs/palladium.md#returning-an-object) transfer a live
reference to the caller even if clearing a list removes its self-reference.
[Removing one item](docs/palladium.md#removing-and-returning-one-item)
uses this rule for a list pop. Negative indices use the stored count,
which can differ from the result of a custom length method.
[The C pop client](docs/palladium.md#returning-an-owned-object-from-c)
has the same result and final world as the named method, including
when removing a reference to the list itself or rolling back on error.
The [physical proof](examples/list_pop/Physical.v) uses CPython's
extracted size, strong item read, slice deletion and release paths.
For a [middle element](docs/palladium.md#a-checked-pop-from-a-physical-list)
the same input state yields a C result, a checked refinement and
a six-step Palladium execution. When [shrinking the allocation](docs/palladium.md#when-a-resize-can-fail)
can fail, the proof also covers restoring every moved pointer.
[The two-frame proof](docs/palladium.md#passing-the-return-value-to-a-second-frame)
uses that reference in a verified second frame and covers exception propagation.
For example, [measuring the popped object](docs/palladium.md#measuring-a-popped-object)
reads the shortened list if the result aliases the receiver. A failure in
the length method leaves the removal in effect.
[The verified checker](docs/palladium.md#computing-a-refinement) infers
an interval for the returned integer and tracks possible exceptions.
It follows aliases through edits to two lists and distinguishes shared
class slots from shared identity. A caller that retries after an error
can see [two different final lengths](docs/palladium.md#when-a-callback-raises-after-changing-the-list).
[Evidence about the callback body](docs/palladium.md#refining-a-known-implementation)
can rule one out.

[Truth tests](docs/palladium.md#testing-before-measuring) can skip a size
callback or dispatch through a different slot. [The C clients for `and`
and `or`](docs/palladium.md#keeping-the-selected-operand-in-c) retain the selected operand
even when testing the first operand mutates it. [Two tuple readers](docs/palladium.md#two-readers-of-one-tuple)
share read permission while retaining separate references. The proof
tracks an item that survives collection of its tuple, including when
two slots pointed at the same object.

[A paired proof](docs/palladium.md#following-cpythons-actual-length-dispatch)
checks a generated C client and a named Palladium program that use a
length method with a side effect. The method appends the list to itself
and returns 7. A direct size read then sees 3. The C proof follows
CPython's dispatcher and append implementation through both spare
capacity and [growth](examples/length/PairedBlock.v), including rollback
on failure. It assumes the initial heap and method tables, a reallocator
and error reporting. The comparison supplies matching executions.

[The shared stack](docs/interop.md#the-shared-stack) runs Python frames
and abstract native entries with guarded recursive calls. In one example
a Python caller invokes a native relay, which calls a Python reader.
The reader replaces a descriptor before returning a name or raising.
Both exits preserve the caller's loans. [The generated C proofs](examples/c_functions/Stack.v)
connect completed `echo` and `relay` calls to matching stack executions.
The [CPython specialization](implementations/cpython/StackClients.v)
uses the extracted reference increment and no-argument call bodies.
The [nested example](examples/c_functions/NestedSafety.v) executes the
generated methods with abstract imports on success and failure.
[EchoInstance.v](implementations/cpython/EchoInstance.v) installs
the generated increment functions for a single call.
[NestedInstance.v](implementations/cpython/NestedInstance.v) keeps
them installed through reentry and checks the complete final heap for
one, four and 21 relays.
[Installing the call wrapper](docs/interop.md#installing-pyobject_callnoargs)
adds CPython's generated `PyObject_CallNoArgs` to the same machine.
Thread-state lookup and the internal vector dispatcher are imports.

## Check the proofs

```sh
nix flake check
```

The check translates the C examples against CPython 3.13 Limited API
headers, compiles the generated Caesium modules and their Iris proofs with
Rocq 9.1.1, and exercises the C clients in a live CPython interpreter.
The [assumption audit](scripts/check-assumptions.py) asks Rocq to check
the global assumptions of the named theorems, lemmas and examples it
finds in the registered handwritten modules. It also asks Rocq for the
dependencies of named client proofs in `Proof.v` files and checks that
every translated `client_*` function occurs there. This allows a client
proof to go through a shared helper. Explicit hypotheses of a theorem
remain obligations for its users.

The build also checks each example library's Python imports against the pinned
CPython source tree's `Misc/stable_abi.toml`. This checks dynamic symbols.
The compiler checks source visibility with `Py_LIMITED_API=0x030D0000` and
the native tests exercise behavior.
To build the proofs interactively, run these commands inside `nix develop`.

```bash
scripts/generate-examples
rocq makefile -f _CoqProject -o Makefile.rocq
make -f Makefile.rocq
python3 scripts/check-assumptions.py
```

The build discovers example directories from `examples/*/Code.v` entries in
`_CoqProject`. Each directory contains a C source with the directory's name,
`Proof.v` and a `check_<name>.py` test. An optional `inspect.c` is compiled
only into the native test library. An optional `embed.c` supplies a standalone
test that controls interpreter startup and shutdown. Both executables and
shared libraries undergo the Stable ABI check. A separate `probes` check
builds any `probe.c` observer with CPython-specific hooks. The translated
clients use Limited API headers in both checks.

The separate `payload` check embeds the [CPython-specific finalizer
fixture](implementations/cpython/argument_payload.c) alongside the
[argument replacement clients](examples/argument_swap/argument_swap.c).
It exercises both getter orders, one or two references to the same
payload, and a finalizer that can keep the payload alive once. The full
CPython headers are confined to the fixture. Its imports are excluded
from the Stable ABI coverage totals.

## Objects and Iris ownership

The [object graph](theories/Runtime/Objects.v) uses logical identities.
A live object has a class, attributes and strong outgoing edges, including
tuple items or class bases when applicable. The closure invariant requires
those edges to point to live objects. Object identities remain distinct
even when a runtime later reuses an address.

The [Iris resources](docs/iris.md) track object facts and
logical roots. A root keeps an object live. Fractional facts give a stable
view of its record. The runtime can update the record with exclusive
ownership. `retain_item_retire_tuple` proves that a client can root an item
and keep it live when its containing tuple retires. None of these rules
requires a particular collector or object layout. The [tracing proof](docs/tracing.md)
shows that a bounded traversal finds exactly the reachable objects
and that pending weak-reference callbacks survive another sweep.
[Cyclic finalizers](docs/finalizers.md) can resurrect an object and raise
an exception while preserving the caller's pending error. [Cyclic weak
references](docs/cyclic-weakrefs.md) stay cleared through resurrection.

[Sequence storage](theories/Iris/SequenceStorage.v) tracks unfilled
positions until a list or tuple is ready for publication. A structural
borrow prevents a concurrent change to the borrowed view. A caller
can instead retain the item before mutation. `reverse_during_release`
proves that this reference remains live through a list replacement
whose cleanup reverses the list. The [tuple implementation](docs/tuple-implementation.md)
realizes reads and promotion directly on the graph. [Sequence builders](docs/sequence-builders.md)
keep incomplete payloads private until every slot is filled. During
[replacement of an occupied tuple slot](docs/occupied-tuple.md), a
destructor called by the setter can already read the new element.
The [tuple witness](docs/occupied-tuple.md#from-allocation-to-a-published-tuple)
checks this observation from allocation through publication. With
[an empty cache](docs/occupied-tuple.md#starting-with-an-empty-cache)
the tuple and the observer can fail to allocate at different points.
Only the latter failure leaves a cached tuple for a retry.
[Sequence conversions](docs/sequence-conversion.md) distinguish a fresh
snapshot from an extra reference to the same exact tuple. An iterable
subclass can call user code while the conversion runs. The [graph
rules](docs/graph-conversion.md) also track ownership through repeated
conversion, [slicing](docs/graph-slices.md) and retirement of old rows.
[Signed indexing](docs/graph-signed.md) follows a list subclass whose
length method reverses the items before a negative index is used.
[Length dispatch](docs/graph-size.md) uses the same object graph to
show when a direct size read bypasses that method and which item a
later read can borrow.
[Length hints](docs/length-hints.md) can affect the initial allocation
after the iterator is acquired. An estimate of zero still allows items.
[Building from an iterator](docs/sequence-iteration.md) follows list and tuple
construction through dispatch, temporary ownership and cleanup on failure.

A [snapshot read](docs/snapshot-index.md) converts an iterable to a list
and retains one item before releasing the temporary. The
[graph proof](docs/graph-index.md) accounts for repeated references and
[retiring the snapshot](docs/snapshot-retirement.md). The same
[list operations](docs/graph-list.md) support a client that
[exchanges a slot](docs/list-exchange.md) and returns the old item.
[Slice assignment](docs/list-splice.md) prepares the source before
clipping the bounds and releases the displaced objects in reverse order.
The retained result of the exchange prevents immediate finalization. In an ordinary
assignment a [finalizer](docs/list-finalizer.md) can observe the
replacement and append it again before the setter returns.

[Sparse dictionaries](docs/storage.md) share the same graph and roots.
`promote_aliases_then_delete` retains a key and value that point to the
same object, then removes the entry through a distinct, equal key. Both
roots remain live after cleanup. [Creation and shallow copies](docs/dictionary-factory.md)
use a bounded allocator. [Keys, values and items](docs/dictionary-projections.md)
produce ordered snapshots, including a fresh pair for each item.
[Clearing a dictionary](docs/dictionary-clear.md) can run a finalizer
that repopulates it. The next snapshot observes the new entry.
A [dictionary implementation](docs/dict-storage.md)
realizes assignment and deletion with colliding identity keys. A
[dictionary client](docs/dict-take.md) holds the original result while
a second hash callback can change the entry or raise.
[A cursor proof](docs/dict-cursor.md) follows a promoted value across
replacement, and [keyword validation](docs/keyword-check.md) checks
the live keys without rehashing them.

[A mapping proxy](docs/graph-proxy.md) keeps its backing mapping alive.
[Optional lookup](docs/proxy-lookup.md) can treat a `KeyError` raised by
a hash callback differently through a proxy and an exact dictionary.
The graph examples cover [mutation before the error](docs/proxy-callback.md)
and [deletion through another reference](docs/proxy-index.md).

The [set implementation](docs/set-storage.md) handles collisions, growth,
deletion and the transfer of a resident key to the caller. Two generated
clients measure the set after an update, including a callback that
leaves the set empty despite a successful insertion.
[Set and frozenset constructors](docs/set-factory.md) allocate a class
edge and an empty table together. A caller either measures and releases
the new set or propagates an allocation failure.
[The exact tuple case](docs/tuple-set.md) retains repeated items
independently while building a private mutable or frozen set.
[Construction from an iterable](docs/iterable-set.md) allows a callback
at every step. On insertion failure, the iterator, current key and
partially built set are released in order with the exception pending.
[Set and dictionary sources](docs/merge-set.md) can reuse cached hashes
when constructing a new set. The direct dictionary proof requires the
saved hashes to be distinct. [Colliding keys](docs/dict-transfer.md)
can call equality, which can [clear the source](docs/dict-collision.md)
while the constructor is still reading it.
[A later search](docs/cached-lookup.md) uses the query's current hash.
If the hash changed, even the identical object can miss.
[Membership clients](docs/set-membership.md) query and release the
temporary, including when equality changes the table during the search.

The [language-independent Iris contracts](theories/Iris/Contract.v)
transfer the runtime state to the selected handler, including during a
callback. [Reference and exception protocols](theories/Iris/Reference.v)
separate logical ownership from the representation of a handle.
A [Caesium binding](theories/CAPI/Binding.v) supplies the concrete call
and result encoding. A runtime written in another language could supply
its own binding. Linking that runtime to C would also require a proof of
interoperability.

[Default class order](docs/class-order.md) computes the C3 linearization,
proves when a conflict is unavoidable and connects inherited lookup
to object roots. A metaclass can supply a different effective order.

[Bound methods](docs/methods.md) keep the callable and any leading
argument live. `implement_method_size` derives the shared size contract
from descriptor binding, invocation, cleanup and conversion, including
Python-defined `__len__` methods. The [callback guide](docs/callbacks.md)
traces a length call through the layers and links the rules for other
Python methods, including reentrant lookup, comparison and cleanup.
[Built-in functions](docs/c-functions.md) use [static method definitions](docs/method-definitions.md).
One client retrieves a code pointer and its borrowed self, then calls
a verified C callback that returns a fresh reference to its argument.
[Descriptors](docs/descriptors.md) connect method binding to class and
instance lookup and retain an interned name, owner and static definition.
[Member access](docs/members.md) tracks field contents after conversion
errors, warnings, deletion and reentrant replacement.

[Vector arguments](docs/vector-arguments.md) keep positional and keyword
arguments live across callbacks, even when a returned value aliases an
argument. `nested_prefix_error` proves restoration of a temporary receiver
slot after a nested call fails. The [vectorcall clients](examples/vectorcall/Proof.v)
cover both method forwarding paths, the writable prefix, packed arguments
and the high bit of the positional count.
[Variadic calls](docs/variadic-calls.md) cover tuple expansion, object
argument sentinels and the point at which a named method call takes
ownership of transferred arguments. With [nested formats](docs/variadic-calls.md#arguments-built-from-a-format),
reservation depends on the number of top-level units. A reservation
failure can leave all six transferred references with the caller.
[Argument parsing](docs/parse-args.md)
tracks borrowed tuple elements, promotion to a strong reference and the
outputs written before a keyword error.
[Positional slots](docs/graph-arguments.md) and
[reentrant keyword lookups](docs/keyword-effects.md) track whether a
borrowed output still has an owner after a later comparison.
[The single-object rules](docs/parse-args.md#single-object-formats) use
the original object even when it is a tuple. [Nested groups](docs/parse-args.md#nested-sequences)
can run a finalizer between two item reads. [Converter cleanup](docs/parse-args.md#converters-and-cleanup)
accounts for partial success and ordered rollback, including a two-path
client that recovers both output cells on error. [Checked borrows](docs/parse-args.md#type-checks-before-borrowing)
cover `O!`, `S`, `Y` and `U`, with promotion of a matching argument.
[Scalar parsing](docs/parse-args.md#scalars) covers 14 integer, truth
and character units. A truth callback can change the next index result
or [the type seen by a later check](examples/parse_args/Mixed.v).
[Borrowed strings](docs/parse-args.md#borrowed-string-parameters)
cover `s`, `z`, `y` and their counted variants, including the different
pointer writes on an embedded-zero error.
[Active views](docs/parse-args.md#active-buffer-views) cover `s*`,
`z*`, `y*` and `w*`. A rollback proof tracks the replacement exception
and the order of two release callbacks.
[Encoded copies](docs/parse-args.md#encoded-copies) cover `es`, `et`
and the counted forms. Only allocations made by the parser are freed
on a later error. A caller-supplied copy survives.
[Mixed formats](docs/parse-args.md#mixed-formats) share one cleanup
queue. An `s*p` client keeps a view live across a Python truth test
and accounts for release on both normal and exceptional exits.
[Mixed keyword calls](docs/parse-args.md#mixed-keyword-units) can skip
a two-pointer type check, write the later predicate result and still
release the first view when a duplicate argument is detected.
[Rollback proofs](docs/keyword-rollback.md) account for finalizers
that change a dictionary or overwrite an output during release.

[Exception stacks](docs/exception-stack.md) give separate roots to
pending, handled and suspended exceptions. Clearing the current handler
can expose its caller's exception. A cleanup proof preserves that
caller's state while the callback installs and raises a temporary
exception and changes an object attribute.

[Thread ownership](docs/thread-ownership.md) separates the interpreter heap
from pending and handled exceptions on each thread. A two-worker example
hands off a shared lock and restores the saved exceptions on a changed heap.
[Automatic thread states](docs/gilstate.md) cover nested GIL scopes and
fresh native threads, including a destructor that reenters Python while
an outer scope releases its state. [Thread-state clients](docs/thread-api.md)
prove the allow-threads macro pair, attachment, swapping, and state
queries using distinct resources for saved and running states.
[Thread and interpreter data](docs/thread-data.md) distinguish borrowed
dictionaries from a frame returned with its own strong reference.
[Asynchronous exceptions](docs/async-exceptions.md) track replacement,
reentrant cancellation and the distinction between queuing and delivery.
[State lifetimes](docs/state-lifecycle.md) cover creating, clearing and
deleting spare thread states and distinguish a raw interpreter from one
that has initialized the dictionaries required for cleanup.
[Subinterpreter visits](docs/subinterpreters.md) save the parent state,
retire the child and restore the parent explicitly. [Interpreter runs](docs/interpreter-run.md)
connect startup, repeated visits and shutdown to the host callback stack.
[Native thread clients](docs/native-threads.md) distinguish Python state
numbers, pthread identifiers and Linux thread IDs. They also check stack
size changes and preservation of the earlier setting on failure.
[Lock ownership](docs/thread-locks.md) supports a protected Iris
proposition and a transferable release token. A failed attempt returns
the caller's share without granting access to the protected data.
[Thread-specific storage](docs/thread-local.md) separates each worker's
cell and invalidates old cells when a key is deleted and recreated.
[Legacy TLS](docs/legacy-tls.md) uses the same rules with integer keys
and covers a platform failure hidden by the void return of a clear.
[Native worker launch](docs/thread-start.md) transfers a lock release
to a callback on successful submission and leaves it with the caller on
failure. Host thread creation and termination are binding assumptions.
[Pending calls](docs/pending-calls.md) transfer payloads to a bounded queue.
The dispatcher proof tracks FIFO order, recursion, signals and callbacks
that submit more work.
[Fork hooks](docs/fork-hooks.md) distinguish the surviving child from the
parent, including the parent cleanup required after a failed fork.

[Synchronous context managers](docs/context-managers.md) use these
resources to retain a bound `__exit__` before calling `__enter__`. The
proof tracks exceptions raised by the body, by exit and by truth testing,
and distinguishes normal control flow from exception suppression. A
[graph implementation](docs/manager-execution.md) executes ten cases,
including a body that replaces the class method while the saved exit
still points at the original function. A [second execution](docs/manager-collection.md)
finds the replacement after collection retires the first invocation’s
bound methods.

## Runtime and C API

[Runtime/Result.v](theories/Runtime/Result.v) defines a completed call as
`Returned value` or `Raised error`. Each API chooses how to encode success
and which C value to return on error. The exception indicator distinguishes
the two cases even if their C return values coincide.

[Runtime/Ssize.v](theories/Runtime/Ssize.v) defines the signed `Py_ssize_t`
range for a target maximum. [Runtime/Length.v](theories/Runtime/Length.v)
requires successful lengths to be nonnegative and uses `-1` on error.
[Dispatch](theories/Runtime/Dispatch.v) models effective slot lookup and
invocation for lengths, unary arithmetic and hashing. Each invocation
relates its initial and final worlds, including nested effects.

[CAPI/Size.v](theories/CAPI/Size.v) gives C clients the Iris contract
`size_spec` for `PyObject_Size`. The general rule `wp_size_result` describes
the return value, receiver ownership and exception state. When a client
can establish that the selected handler preserves the world and returns
a particular length, `wp_size_known_length` yields that exact result.
`size_spec_equiv` proves both directions of the equivalence between
this C contract and the [generic size contract](theories/Iris/Size.v)
specialized to Caesium. `wp_size_known_tuple` derives a length from a
fractional tuple fact and evidence about its effective class slot.

[Interpreter metadata](docs/metadata.md) gives read access to process
strings and snapshots of the configured paths. The tests use both a
fresh embedding process and the running interpreter.
[Preconfiguration](docs/preconfiguration.md) covers replacing the program
name and Python home before initialization and protecting the source
from deallocation during replacement. [Low-level exit callbacks](docs/exit-callbacks.md)
transfer resources on successful registration and run in reverse order
after interpreter cleanup. [Embedding](docs/embedding.md) covers repeated
starts, public status flags and the effect of stream failures on shutdown.
[Command-line entry points](docs/main-program.md) cover wide and byte
arguments, early exits, program execution and global path cleanup.
[Process termination](docs/termination.md) distinguishes orderly exit
from a fatal abort and states the host obligations.

[File-like callbacks](docs/file-objects.md) use shared [sequencing
and cleanup rules](theories/Runtime/Effects.v). The echo client releases
the line it reads, including when a Python writer raises an exception.

[Memory contracts](docs/memory.md) cover all twelve allocation and
release operations across the raw, memory and object domains. The
proofs track block ownership on failure, preserved bytes across resize
and the full mathematical size of a calloc request.

[Object initialization](docs/object-init.md) connects an object-domain
allocation to an instance with a class edge and a strong reference. The
proofs distinguish preserved bytes from a generic allocator's zeroed
payload, and follow a custom `tp_alloc` slot through `PyType_GenericNew`.

[Buffer exports](docs/buffer-exports.md) separate lifetime from byte
access. Two views of a bytearray may alias. A write through one view
can be observed through the other, and resizing must wait for both
exports to be released. [Buffer layout](docs/buffer-layout.md) covers
contiguity, stride construction, dynamic format lookup and byte reads
through reversed or indirect views. A [stack-based C client](docs/buffer-access.md)
acquires a view, reads its byte count and releases the actual exporter
even when Python callbacks change the underlying object. [Buffer copying](docs/buffer-copy.md)
covers a verified gather and scatter round trip and the access conditions
for copying between two Python objects. [Memoryview clients](docs/memory-views.md)
distinguish shared exports, external storage and private copies. A child
view keeps the backing storage on loan after the parent releases it.

## CPython implementation proofs

[Built-in function getters](docs/cpython-c-functions.md) link retrieved
code and self pointers to a verified indirect call. The exact echo example
uses the CPython retain helpers to create the returned reference.
[Exception diagnostics](docs/cpython-diagnostics.md) follow C strings
through decoding, exception installation and temporary release.
[Memory dispatch](docs/cpython-memory.md) covers all twelve allocation
and release functions. [Object initialization](docs/cpython-init.md)
connects raw storage, header writes and class edges. [GC allocation](docs/cpython-gc.md)
tracks list links, scheduling and deallocation. [Recovery](docs/cpython-recovery.md)
follows an allocation failure into CPython's reserved memory exceptions.
These proofs depend on the stated library, allocator, atomic operation
and initial heap contracts.

[Buffer ownership](docs/cpython-buffer.md) links the stack-based size
client to CPython's `PyObject_GetBuffer` and `PyBuffer_Release`. Release
clears the descriptor's owner pointer before decrementing the reference.
The general proof uses contracts for exporter callbacks and the final
deallocator. For [known bytes](implementations/cpython/BytesClients.v),
the proof follows the actual exporter and uses the caller's reference to
show that release cannot trigger deallocation.
[Buffer geometry](docs/cpython.md#buffer-geometry) links the stride,
pointer and contiguity clients to the CPython implementations. One
example follows a reversed row and reads the selected byte using a
separate permission for the target.

[Identity.v](implementations/cpython/Identity.v) verifies `Py_Is`,
`Py_IsNone`, `Py_IsTrue` and `Py_IsFalse` from the pinned CPython source.
The [linked proofs](docs/cpython.md) compose those bodies with the
generated C wrappers. One sufficient heap representation owns a byte at
the start of each live object. This establishes pointer liveness and
separation without reading the byte. Function-table entries, the mapping
of singleton globals and the trusted C translation remain assumptions.

The [generator](scripts/generate-cpython) preprocesses CPython's
`Objects/object.c` with its internal headers, extracts the identity
functions and checks that preprocessing the reduced translation unit
preserves their bodies. Both the flake and `scripts/generate-examples`
generate the Rocq input. The dev shell exposes the pinned archive as
`SNAKEEYES_CPYTHON_SOURCE`.

[Size dispatch](implementations/cpython/Size.v) covers the six object,
sequence and mapping size and length functions. It reads the actual
method tables, checks for missing slots and invokes the selected callback.
The [generator](scripts/generate-cpython-runtime) checks the C layouts it
uses against the pinned CPython headers. [The proof notes](docs/cpython.md)
explain the source adaptations and the remaining assumptions about
callbacks, diagnostics and linking.

[Sequence search](docs/cpython-search.md) follows public membership,
count and index calls through the iterator loop. One generated client
first asks a membership slot, then counts by iteration. A separate
index proof uses an explicit adaptation of the wrapping increment.

[Vectorcall](docs/cpython-vectorcall.md) follows the public entry points
through method lookup, argument adjustment and the selected call path.
[One client](docs/cpython-vectorcall.md#repeated-calls-and-allocation)
constructs a C function and calls it repeatedly. The proof follows the
constructor's vector entry to a generated echo callback and accounts for
a fresh logical root on each successful call. It includes the
[recursion guard](docs/cpython-recursion.md) and a
[model of the external byte copy](docs/cpython-vectorcall.md#a-library-model-for-the-copy).
For Python-defined comparisons, the
[method slot](docs/cpython-comparison.md#comparison-methods-on-python-classes)
clears a lookup error and returns `NotImplemented`. A method body that
raises keeps its exception pending.

[Truth dispatch](implementations/cpython/Truth.v) covers `PyObject_IsTrue`
and `PyObject_Not`. After the singleton checks and `nb_bool`, it tries
mapping length before sequence length, the reverse of size dispatch.
[Hash dispatch](docs/cpython-hash.md) verifies the slot test, optional
type preparation, second lookup and unhashable diagnostic. Preparation
and custom slots have explicit contracts. The Python hash case also
follows the extracted `slot_tp_hash` through descriptor lookup, method
invocation and integer conversion, assuming the primitive call contracts.
[Integer hashing](docs/cpython-hash.md#integer-hashing) includes the
multi-digit rotation and reduction loop. For negative signs the proof
uses checked signed and unsigned views of the same machine word.
[Structural checks](implementations/cpython/Protocol.v) cover all eight
queries in the protocol client. The linked proofs read concrete method
fields and flags while preserving the incoming exception indicator.
[Type proofs](implementations/cpython/Types.v) cover `PyType_GetFlags`
and `PyType_IsSubtype`, including the method resolution order scan and
the base chain used before the MRO exists. [Type metadata](docs/cpython-type-info.md)
connects per-instance storage, Stable ABI slot numbers and module lookups
to the extracted accessors.
[Container size proofs](implementations/cpython/Container.v) link seven
typed size clients to the built-in payload readers. These proofs require
a matching receiver family and access to its size field.
[Indexed clients](implementations/cpython/IndexedClients.v) link list and
tuple reads to CPython. A [checked unsigned read](implementations/cpython/UnsignedIndex.v)
covers negative list indices on this target. The original signed cast
still lacks an execution rule for negative inputs in Caesium.
[List append](docs/cpython-list.md) follows both storage paths and
the subsequent indexed read. On growth the proof tracks every
existing pointer through `PyMem_Realloc`. It relies on a contract for
the installed allocator. A failed request restores the original list
and installs a reserved memory exception.
[The API proof](docs/cpython-list.md#from-the-physical-heap-to-the-api)
links these stores to graph edges, including repeated items and
self-append, and gives the generated append client its shared Iris contract.
[Reversal](docs/cpython-list.md) uses the same heap and count model,
so one generated client can append and then reverse the resulting list.
[Deletion and clear](docs/cpython-list.md#deletion-rollback-and-clear)
follow the displacement of array entries, resize and rollback.
Clearing detaches the array before releasing items in reverse order.
[In-place repetition](docs/cpython-list.md#sequence-repetition) uses that
clear path for nonpositive multipliers. [In-place concatenation](docs/cpython-list.md#in-place-concatenation)
handles self-extension and distinct exact lists. [List conversion](docs/cpython-list.md#sequence-list-conversion)
verifies a strong item read through cleanup of the temporary. [Tuple
conversion](docs/cpython-tuple.md) transfers the copied references to
tuple slots and handles the empty singleton. [A subsequent size check
and item read](docs/cpython-tuple.md#copying-measuring-and-retaining)
use those slots to retain an item. On a free-list hit the proof also
identifies the returned tuple's address.
[Reference increments](implementations/cpython/Increment.v) check both
the ordinary increment and the no-store path for a saturated count.
[Reference counts](docs/reference-counts.md) connect these memory
operations to graph edges and client roots. Four clients use the
checked increment to acquire ownership, including tuple promotion
and strong list reads. The [iteration clients](implementations/cpython/NextClients.v)
link `PyIter_Next`, `Py_DecRef` and `PyErr_Occurred` to the same physical
header and thread model. [Exception matching](implementations/cpython/GivenStop.v)
reduces the class test to type flags and subtype data. The slot callback
and last-reference deallocator remain explicit premises.

[Signed integer conversion](implementations/cpython/LongClients.v) follows
`PyLong_AsSsize_t` from the physical digits to the exception indicator.
The successful `-1` case uses no error setter. The [proof notes](docs/cpython.md)
describe the target-specific sign helper and loop transformations.

The [exception indicator](implementations/cpython/Indicator.v) proof
links `PyErr_Occurred` to the current thread's pending exception and its
type. [Thread.v](implementations/cpython/Thread.v) checks the corresponding
thread-local lookup for a fixed interpreter thread. The [CPython
`PyErr_FormatV` proof](docs/cpython.md#formatting-a-pending-exception)
follows a C client through clearing the old exception, testing the
formatted message pointer and releasing a successful message.

## Length client example

[examples/length](examples/length) contains the C program, native tests,
and client proof. RefinedC translates `length.c` into the generated
`Code.v`. The [proof](examples/length/Proof.v) applies the API rules to
those generated function bodies.

- `wp_client_result` shows that the forwarding client returns the size
  result and preserves the caller's receiver resource, including on error.
- [`wp_client_class_length`](examples/length/Method.v) derives the selected
  Python method from the object and class records. An instance attribute
  named `__len__` does not change that selection.
- [Registration](examples/length/Registration.v) verifies the write of
  `box_length` into the slot array and the call to `PyType_FromSpec`.
  With a preserved slot, querying the new type yields a callback
  returning seven.
- `wp_client_selected_box` shows that dispatch to the example's C length
  slot returns seven and preserves the original world. The lookup premise
  concerns the handler selected at this call. The Python heap type is mutable.

The general client theorem assumes the runtime satisfies `size_spec`,
including safety during callbacks. The CPython proofs `wp_linked_box` and
`wp_linked_mapping_box` start at the client and follow the generated
`PyObject_Size` and `Py_TYPE` code through the sequence and mapping paths,
respectively. Both invoke the generated `box_length` body and return seven.
The source-to-Caesium translation trusts the pinned RefinedC frontend and
Cerberus's C model. The generation script selects Cerberus's POSIX headers
and the x86-64 Linux definitions of `UCHAR_MAX`, `intmax_t`, and `uintmax_t`.
CPython's implementation of type creation, the construction of the
physical method tables and full runtime refinement remain open.

## Stable ABI coverage

The [C API contracts](theories/CAPI) describe successful calls, exceptions
and resources for clients. The [runtime relations](theories/Runtime) leave
object representation, slot implementations, reference accounting and
callback effects to a runtime binding. Some rules require specific type or
slot evidence. The examples count API spellings, including aliases that
CPython's headers map to the same symbol.

Run the inventory inside `nix develop`.

```sh
python3 scripts/coverage.py
python3 scripts/coverage.py --prefix PyNumber_ --list covered
python3 scripts/coverage.py --prefix PyArg_ --list clients
python3 scripts/coverage.py --list missing
```

`--list clients` prints each C call site, its wrapper name and the first
reference to the generated body in the corresponding `Proof.v`.

The C clients cover all 704 public function names in the pinned manifest
after excluding ABI-only entries and applying the target header's platform
conditions. The build fails if a target name goes missing. The inventory
counts calls in `client_*` C bodies and checks that each wrapper's generated
definition appears in the corresponding proof file. It excludes native test
adapters, type registration, data symbols and macros without manifest
function entries. This is a source inventory. Rocq separately checks the
proofs against the specified preconditions. A name can have a proved client
for a restricted class of arguments while other cases remain open.

### Length, truth and exceptions

- `PyObject_Length` uses the same contract as `PyObject_Size`. Both C
  forwarding clients preserve the runtime's postcondition.
- `PyObject_IsTrue` and `PyObject_Not` share a [truth protocol](theories/Runtime/Truth.v)
  and an [Iris contract](theories/CAPI/Truth.v). An effective boolean slot takes
  precedence over the effective length slot, with a true default if neither
  exists. A callback can change the world or raise. Negation changes only a
  successful result. The [client proof](examples/truth/Proof.v) covers both
  generated functions. See the [object protocol](https://docs.python.org/3.13/c-api/object.html#c.PyObject_IsTrue).
- `PySequence_Size`, `PySequence_Length`, `PyMapping_Size` and `PyMapping_Length`
  use only the selected protocol's slot. `PyObject_Size` prefers the sequence
  slot when both exist. The [length clients](examples/length/Proof.v) share
  the same postcondition across both spellings.
- `PyList_Size`, `PyTuple_Size`, `PyDict_Size`, `PySet_Size`, `PyBytes_Size`,
  `PyByteArray_Size`, and `PyUnicode_GetLength`
  have a [typed-receiver contract](theories/CAPI/ContainerSize.v). A caller
  that establishes the built-in payload size gets that exact count and
  keeps the receiver and runtime resources. The contract covers fully
  initialized instances and subclasses of the required type. It counts
  entries for containers, octets for byte buffers and code points for strings.
  The native checks
  exercise subclass overrides, embedded NULs and non-BMP text.
- `PyLong_AsSsize_t` converts an integer payload in the signed target range.
  Its `-1` return can be a value or an error. The [conversion probe](examples/integer/integer.c)
  calls `PyErr_Occurred` after conversion. Its [proof](examples/integer/Proof.v)
  gives a null pointer on every success, including conversion of `-1`, and a
  borrowed non-null pointer to the exception type on failure. Reading the
  indicator preserves the pending exception. The runtime binding supplies
  the integer payload, error construction, and exception-type addresses.
- `PyErr_Clear` leaves an empty indicator. When there was a pending exception,
  releasing its reference can run finalizers. The [recovery client](examples/integer/Proof.v)
  proves that a failed conversion can be discarded and checked again, while
  allowing those finalizers to change the runtime world.
- `PyErr_GetRaisedException` transfers a strong reference to the caller and
  clears the indicator. `PyErr_SetRaisedException` consumes that reference.
  Composing the two restores the same exception instance, including the
  empty-indicator case. The [Iris contracts](theories/CAPI/Exception.v)
  distinguish ownership of the instance from borrowing its type.
- [Error setters and matching](examples/errors/Proof.v) cover
  `PyErr_SetNone`, `PyErr_SetObject`, `PyErr_SetString`, `PyErr_BadArgument`,
  `PyErr_NoMemory`, and the exported release-build `PyErr_BadInternalCall`.
  The latter's macro inserts a filename literal unsupported by the frontend.
  The [runtime rules](theories/Runtime/Errors.v) allow exception construction
  to fail and include implicit chaining to the handled exception.
  `PyErr_GivenExceptionMatches` and `PyErr_ExceptionMatches` search nested
  tuples using the actual type hierarchy. `wp_set_matches` checks the
  pending error after construction, which may differ from the requested type.
- [Exception setup](docs/exception-setup.md) covers creating exception
  classes, updating a supplied namespace and constructing import errors.
  `wp_capture` takes ownership of the exception that was actually raised
  and returns it with a clear indicator.
- [Reporting errno](docs/errno-errors.md) covers the four
  `PyErr_SetFromErrno` variants. A client overflows `PyOS_strtol`, uses
  the resulting `ERANGE` and captures the exception as a strong reference.
- [Exception reporting](docs/reporting.md) covers display, unraisable
  errors and printing through `sys.excepthook`. The printing contract
  distinguishes a normal return from a `SystemExit` path.
- [Formatted errors and warnings](docs/formatted-errors.md) handle a
  replacement exception, constructor failure and the optional source
  passed to a warning display hook. [Typed clients](examples/format_alerts/Callback.v)
  can prove that an exception raised by `__repr__` reaches the caller
  before the requested constructor or warning filter runs.
- [Warnings](docs/warnings.md) track filtering, registry updates,
  suppression and escalation to an exception. A zero status can mean
  the warning was displayed or suppressed.
- [Signal delivery](docs/signals.md) distinguishes a simulated interrupt
  from invoking a handler. The clients consume a pending SIGINT or check
  signals and propagate a callback error.
- [Native signal dispositions](docs/native-signals.md) explain why restoring
  a handler address can still change its flags and blocked signal set.
- [Compilation](docs/compilation.md) proves a client can compile and run an
  expression, releasing the temporary code object on both evaluation paths.
- [Evaluation](docs/evaluation.md) covers code objects, argument vectors,
  closure cells, frame dispatch and error capture. A CPython-only test
  reproduces a null return with no exception on keyword allocation failure.
  A [retrying client](docs/evaluation.md#saving-the-first-exception-across-a-retry)
  saves the first exception while a second evaluation runs.
- [Frame reflection](docs/frame-scopes.md) accounts for borrowed and owned
  namespaces, the cached locals dictionary and the distinct results of
  namespace queries when the interpreter has no active Python frame.
- [Frames and tracebacks](docs/traceback.md) cover a borrowed frame's
  code and line number, adding a traceback and printing it. The printer
  follows the links as they stand after callbacks into the writer.
- [Syntax locations](docs/syntax-location.md) cover source-line recovery
  and annotating an exception. `PyErr_ProgramText` can return text with a
  pending tokenizer error on the pinned interpreter. The client checks
  both observations.
- [Exception state](examples/state/Proof.v) separates the pending indicator
  from the handled exception visible to `sys.exception()`. Getting the
  handled exception supplies an optional strong reference. Setting it
  borrows its input, while `PyErr_SetExcInfo` consumes all three inputs.
  For runtimes with normalized pending errors, `wp_roundtrip` proves that
  `PyErr_Fetch` followed immediately by `PyErr_Restore` preserves the exact
  indicator. The restore rule requires a triple still consistent with the
  instance. [Normalization](theories/Runtime/State.v) can retry after a
  constructor failure and keeps the traceback slot separate.
- [Exception fields](examples/fields/Proof.v) include args, traceback,
  cause, context and the borrowed name of an exception class. The client
  that copies context to cause transfers the getter's reference to the
  setter. The [replacement rule](theories/Runtime/ExceptionFields.v)
  records context suppression and the cause update before releasing the
  old cause, whose finalizer can update the fields again.
- [Unicode error clients](examples/unicode_errors/Proof.v) cover decode,
  encode and translate errors. The [field rules](docs/exception-fields.md)
  distinguish byte offsets from code point offsets and explain how getters
  clip start and end positions. The round-trip proofs include empty inputs
  and failed getters that leave the caller's output slot unchanged.

[Recursion guards](docs/recursion.md) track the C call budget separately
from Python frame depth. The clients balance successful entries and
distinguish representation cycles from failures.

### Structural checks, iteration and references

- [Protocol checks](examples/protocol/Proof.v) cover `PyCallable_Check`,
  `PySequence_Check`, `PyMapping_Check`, `PyIndex_Check`, `PyNumber_Check`,
  `PyIter_Check`, `PyAIter_Check` and `PyObject_CheckBuffer`. The
  [CPython 3.13 rules](theories/Runtime/Protocol.v) inspect effective type
  capabilities without calling user methods. Objects can pass both the
  mapping and sequence checks.
- [Iteration](theories/Runtime/Iteration.v) covers `PyObject_GetIter`,
  `PyObject_GetAIter`, `PyObject_SelfIter` and `PyIter_Next`. Only synchronous
  acquisition has a sequence fallback. A next call may yield an owned
  reference, exhaust the iterator with a clear indicator, or propagate an
  exception. Exhaustion includes clearing a `StopIteration` subclass.
- [Iterator construction and sending](docs/iterators.md) cover
  `PySeqIter_New`, `PyCallIter_New` and `PyIter_Send`. The
  [C client](examples/send/Proof.v) keeps a final result, releases a
  yielded item, and propagates an exception with a null result.
  [Iterator ownership](docs/iterator-storage.md) ties an active cursor to
  its sources. The proof handles list growth, nested calls during release
  and retirement after exhaustion.
- [Reference contracts](theories/CAPI/Reference.v) cover `Py_IncRef` and
  `Py_DecRef`, including null arguments. The [skip client](examples/iteration/Proof.v)
  advances an iterator, releases any yielded item and checks the exception
  indicator. Its proof accounts for re-entry during finalization.

### Arithmetic, hashing and search

- [Unary operators](theories/CAPI/Number.v) cover `PyNumber_Positive`,
  `PyNumber_Negative`, `PyNumber_Absolute` and `PyNumber_Invert`. A successful
  handler can return any object, including the receiver, with a new reference.
  A known integer handler can establish a more precise payload.
- [Hash clients](examples/number/Proof.v) cover `PyObject_Hash` and
  `PyObject_HashNotImplemented`. A converted hash fits the signed target
  width and reserves `-1` for failure.
- [Sequence search](theories/Runtime/Search.v) uses the membership slot when
  available for `PySequence_Contains` and `PySequence_In`. The iterator
  fallback, `PySequence_Count` and `PySequence_Index` share a scan relation.
  It tracks short-circuiting, overflow, absence and iterator cleanup.
  The [client proofs](examples/search/Proof.v) allow the two argument
  pointers to coincide when the caller can supply both receiver resources.

### Attribute and item lookup

The [lookup clients](examples/lookup/Proof.v) cover `PyObject_GetAttr`,
`PyObject_GetItem`, `PyObject_GetOptionalAttr`, `PyMapping_GetOptionalItem`,
`PyObject_HasAttr`, `PyMapping_HasKey` and both `WithError` variants.
Attribute names require Unicode evidence. The [runtime model](theories/Runtime/Lookup.v)
classifies `AttributeError` and `KeyError` as misses for their respective
protocols. The optional clients read a local output pointer initialized by
the API on every path. A Python `None` result still carries a strong reference.
The checked presence calls propagate other errors. The older calls report
them through the unraisable hook and return zero.

[Generic access](docs/attributes.md) models class lookup, descriptor
precedence and instance storage. The [write and read client](examples/attributes/Proof.v)
distinguishes a fresh store from replacement that may invoke a finalizer.
Direct dictionary replacement needs evidence that the layout supports it.
Palladium can [call a custom attribute slot](docs/palladium.md#calling-a-custom-attribute-slot)
and track a [name expression that changes the slot](docs/palladium.md#when-the-name-changes-the-lookup-slot)
before the next lookup. A [zero-argument call](docs/palladium.md#checking-the-zero-argument-path-through-the-class-change)
uses the generated `tp_call` fallback, empty tuple singleton and
recursion guard.

### Modules

[Static module definitions](docs/module-def.md) receive a process-wide
index on first initialization. A client proves the index remains stable
on a second call and reads it back through the public fields.
[Interpreter module state](docs/state-modules.md) distinguishes the
per-index list from `sys.modules` and accounts for reentrant replacement
on both addition and removal. [Module methods](docs/module-functions.md)
can be installed partially if a later entry fails or a setter raises.
[Extension creation](docs/module-creation.md) validates slots, checks ABI
versions and tracks cleanup when a custom creator returns a candidate
with a pending exception. The [execution client](docs/module-execution.md)
runs the slots and releases the candidate exactly once on execution failure.

[System dictionary clients](docs/sys-objects.md) cover get, set, options
and warnings. They account for a finalizer replacing the options dictionary
or repopulating the warning list while the operation is still running.
[Stream output](docs/sys-output.md) covers bounded and full formatting,
stream replacement during a write, fallback and saved exceptions.
[Typed stream clients](docs/sys-output.md#typed-unicode-fields) follow
redirection during `repr` and distinguish embedded zeros in a Python
write from the terminator seen by `fputs`.
[Argument-vector setters](docs/sys-argv.md) cover POSIX path handling,
isolated mode and explicit assumptions excluding fatal exits.
[Audit clients](docs/audit.md) handle native and Python listeners, null
argument lists, tuple validation and packing one object for `PySys_Audit`.
The [variadic proof](docs/audit.md#building-the-event-arguments) shows
when converters run and which exception survives an error in cleanup.

[Import cache](docs/import-cache.md) covers module lookup, revalidation
after callbacks and a client that adds a module only on a clean miss.
[Module execution](docs/import-execution.md) covers compiling and publishing
code, including a module that replaces its own cache entry while running.
[Frozen imports](docs/frozen-imports.md) distinguish an absent module from
failure and document two excluded package setup failures in CPython. [Path hooks](docs/path-hooks.md)
track recursive entry, lookup errors and changes to the hook list.
[Absolute and relative imports](docs/import-level.md) connect package
resolution, cache lookup and loader callbacks to the object selected by
an import with or without a fromlist. A
[repeated import](docs/import-level.md#a-finalizer-can-rescue-the-first-result)
uses a reference installed in the cache by a finalizer during the
first call. [Import hooks](docs/import-hooks.md)
cover frame and builtins lookup, the high-level import result and reloading
a module even when it replaces itself. [Bytecode metadata](docs/import-metadata.md)
distinguishes the static cache tag from a magic number obtained through
Python attribute access and integer conversion. [Built-in registration](docs/builtin-table.md)
tracks callback and name lifetimes before startup and the selection order
when two entries use the same name.

[Module clients](docs/modules.md) cover construction, metadata,
dictionary borrows, private pointers, adding values and setting
documentation. [`wp_add_owned`](examples/modules/Proof.v) derives the
`PyModule_Add` ownership contract from the legacy `PyModule_AddObject`
by calling `Py_DecRef` only when the insertion fails.

[Capsules](docs/capsules.md) store foreign pointer identities. The
[client proofs](examples/capsules/Proof.v) account for name-buffer
lifetime, replacement, validation, optional fields and dotted imports.
A separate deallocation rule handles the destructor.

### Constants and identity

The [constant clients](examples/constants/Proof.v) cover all ten Python 3.13
constant identifiers and the exported functions `Py_Is`, `Py_IsNone`,
`Py_IsFalse` and `Py_IsTrue`. Identity bypasses Python equality and truth
testing. A borrowed constant remains live until interpreter finalization.
[wp_promote_constant](examples/constants/Proof.v) proves that composing
`Py_GetConstantBorrowed` with `Py_XNewRef` satisfies the strong getter
contract, including the null return and pending exception for an invalid ID.
The [CPython proofs](implementations/cpython/ConstantClients.v) link both
getters to their clients. For valid IDs the truth-by-identity client reads
the interpreter table and follows the call through `Py_IsTrue` to `Py_Is`.
The [count model](docs/reference-counts.md) explains why obtaining a
strong reference from an immortal constant leaves the count unchanged.

### Numeric dispatch and conversions

[Integer literals and pointers](docs/long-conversion.md) cover radix
selection, syntax errors, digit limits, address ranges and the extra
provenance evidence needed to recover a usable C pointer.

- The [operator clients](examples/operators/Proof.v) cover the ordinary and
  in-place binary number operations, `PyNumber_Divmod`, `PyNumber_Power` and
  `PyNumber_InPlacePower`. [Dispatch](theories/Runtime/Operators.v) tries
  effective slots in order, giving a distinct subtype handler priority.
  Returning `NotImplemented` continues with the world left by the callback.
  Raising stops the search. Addition and multiplication can fall back to
  sequence operations.
- [Number conversions](examples/conversion/Proof.v) cover `PyNumber_Index`,
  `PyNumber_Long`, `PyNumber_Float`, `PyNumber_ToBase` and
  [`PyNumber_AsSsize_t`](docs/number-size.md). A null exception class
  requests clipping on integer overflow. An exception raised during
  index conversion still propagates.
  Together with the unary operators and `PyNumber_Check`, the clients
  exercise all 37 public `PyNumber_*` function names on this target.
  [The base conversion client](docs/indexed-result.md) keeps a borrowed
  UTF-8 view live while parsing the result. [Integer dispatch](docs/number-long.md)
  covers method replacement and retry, including [text input](docs/long-input.md)
  and [mutable exporters](docs/number-buffer.md).
- [C integer conversions](examples/integral/Proof.v) distinguish checked
  signed conversions, checked unsigned conversions and unsigned masks.
  `PyLong_AsLongAndOverflow` and `PyLong_AsLongLongAndOverflow` report
  overflow through caller-owned storage, with a clear exception indicator.
  [The order of release and error reporting](docs/long-order.md) matters
  for `PyLong_AsLong` and `PyLong_AsLongLong`. A finalizer on the
  temporary integer can distinguish the two even on LP64.
  [Overflow cells](docs/overflow-cell.md) model a callback reading or
  overwriting the same `int` as the caller.
  The [runtime rules](theories/Runtime/Integral.v) also describe integer
  constructors and `PyBool_FromLong`. A strong reference may point to a
  cached integer or boolean.
- The [floating-point clients](examples/floating/Proof.v) return opaque C
  doubles, discard them before checking the exception indicator, or pass
  limits directly to constructors such as `PyFloat_FromDouble(PyFloat_GetMax())`.
  The [runtime rules](theories/Runtime/Floating.v) distinguish a successful
  `-1.0` from a conversion failure and describe complex component lookup.
  With the pinned RefinedC frontend, these proofs avoid double parameters,
  local storage, comparisons and arithmetic. A [native test adapter](examples/floating/inspect.c)
  checks the actual error sentinel alongside the exception indicator.
  [Input parsing](docs/float-input.md), [float dispatch](docs/number-float.md)
  and [complex methods](docs/complex-methods.md) track calls, temporary
  ownership and errors without requiring a model of rounding.
- [Double conversion](docs/double-conversion.md) covers decimal prefixes,
  the end pointer, special values, rendering and ownership of the output.
  Rounding and digit generation operate on the same opaque values.

### Containers and ownership

- [List and tuple construction](examples/construction/Proof.v) uses a
  private construction resource for the slots of a newly allocated
  container. A null slot differs from a slot containing Python `None`.
  Publication requires a reference in every slot. `wp_one` verifies the
  generated allocation branch for both kinds of container. If allocation
  succeeds, the client retains its input, transfers the new reference into
  slot zero and returns a strong reference to the completed singleton.
  On failure the client propagates the allocation error without retaining
  the input. The [store rules](theories/Runtime/Construction.v) also cover
  replacement, bad indices and refusal of a shared tuple write.
  The [linked singleton proof](implementations/cpython/ListBuilderClients.v)
  uses [CPython’s private construction paths](docs/cpython-list.md#private-construction),
  including allocation and reuse of a list header.
- [Tuple packing](docs/tuple-pack.md) verifies that a caller can supply
  one live reference twice to `PyTuple_Pack`. The tuple owns both entries
  and the caller keeps its reference on either exit.
- [Building values](docs/build-value.md) covers object references, integers,
  characters, bytes, text and [converter callbacks](docs/build-value.md#converters)
  through `Py_BuildValue` and `Py_VaBuildValue`.
  A [round trip](examples/build_scalar/Proof.v) distinguishes a successful
  result of −1 from an error. An allocation failure probe
  checks both orders in which CPython can release transferred references.
  [Group construction](docs/build-groups.md) accounts for the callbacks
  still executed during cleanup, even after a conversion raised.
  The [client proof](docs/build-groups.md#predicting-a-failed-groups-trace)
  predicts the order of converter calls and capsule destruction.
- [Indexed access](examples/indexed/Proof.v) covers list and tuple getters,
  `PyList_GetItemRef`, `PyList_SetItem`, `PyList_Insert` and sequence item
  reads, assignments and deletions. The concrete getters require initialized
  payloads and reject negative indices. Sequence operations can invoke the
  length slot to adjust a negative index.
- The list assignment client acquires a reference before calling
  `PyList_SetItem`, which consumes it even on failure. On success
  [replace_before_release](theories/Runtime/Indexed.v) identifies the world
  in which the incoming item is installed. Releasing the old item can run a
  finalizer that changes the list again.
- [Mutations](examples/mutation/Proof.v) cover setting and deleting attributes,
  generic items and dictionary entries, list append, reverse and sort,
  dictionary and set membership, and set add, discard, pop and clear.
  [The model](theories/Runtime/Mutation.v) allows effects on failure. A
  successful sort gives a permutation of the input. Discarding a key can
  release a resident object distinct from the equal search key.
  [Set insertion and removal](docs/set-insertion.md) explain how a
  successful add can leave the set empty and a failed resize can leave
  a new key in the set. A [set implementation](docs/set-storage.md)
  over the object graph proves the five operations with linear probing,
  explicit root transfers and identity equality.
- [Collection clients](examples/collections/Proof.v) cover dictionary creation,
  copying and clearing, keys, values and items for dictionaries and mappings,
  sequence conversion to lists and tuples, `PyList_AsTuple`, `PySet_New` and
  `PyFrozenSet_New`. A dictionary projection reads storage. A mapping
  [projection on a subclass](docs/mapping-methods.md) can invoke an override.
  The [fast sequence proof](docs/fast-sequence.md) reuses the same rules
  for acquiring an iterator and handling errors. The
  [conversion programs](docs/conversion-programs.md) instantiate those
  operations with a finite input and track reentrant releases. The model permits
  re-entry during allocation before the storage snapshot.
  [Sequence construction](docs/array-drain.md) follows the actual yields
  through changes in capacity, publication and failure cleanup. A
  [finite source](docs/array-execution.md) supplies a bound independently
  of the length hint. [Failure rules](docs/array-failure.md) distinguish the
  last yield from the unread suffix. [Transferring roots](docs/array-transfer.md)
  accounts for each occurrence, including repeated items.
  [Two conversions of one iterator](docs/graph-collection.md) can produce
  a populated tuple followed by an empty list.
- [Dictionary lookups](examples/dictionary/Proof.v) cover `PyDict_GetItem`,
  `PyDict_GetItemWithError` and `PyDict_GetItemRef`. A missing key and a
  `KeyError` from hashing are distinct in the checked variants. The strong
  getter initializes the caller's output slot on every path.
- [Dictionary traversal](examples/dict_walk/Proof.v) covers `PyDict_Next`,
  `PyDictProxy_New` and `PyArg_ValidateKeywordArguments`. A generated
  loop counts live entries even when the [cursor](theories/Runtime/DictWalk.v)
  skips deleted slots. A second client promotes a borrowed value before
  a possible mutation. On exhaustion it leaves the output unread.
- [Dictionary merges](docs/dictionaries.md) cover `PyDict_Merge`,
  `PyDict_Update` and `PyDict_MergeFromSeq2`. A [two-stage client](examples/dict_merge/Proof.v)
  fills missing keys from defaults and applies changes only on success.
  A failure can preserve an earlier prefix of writes.
- [Reference promotion](theories/CAPI/Reference.v) covers `Py_NewRef` and
  `Py_XNewRef` through their exported ABI functions. The tuple and dictionary
  clients immediately promote borrowed results with `Py_XNewRef`. The
  borrowed address requires evidence of liveness in the current world.
  A null result preserves any pending exception. A successful promotion
  supplies a strong reference that can survive removal from the container.

### Garbage collection

[Collection controls and GC storage](docs/gc.md) distinguish a disabled
collector from a recursive request. They account for callback effects,
saved exception roots, finalization and the permissions required to
relink or delete a container.

### Weak references

The [weak reference clients](examples/weakrefs/Proof.v) construct references
and proxies with optional callbacks. A dead reference gives a borrowed
Python `None` from `PyWeakref_GetObject` and a null output with status zero
from `PyWeakref_GetRef`. The `client_lock` proof follows the C status test
and only reads the slot when it holds a strong reference. In particular
it needs no output initialization guarantee on an error.

The [cleanup rules](theories/Runtime/Weakrefs.v) require a deallocator's
permission for `PyObject_ClearWeakRefs`. They detach the references before
callbacks, report callback exceptions as unraisable, and preserve the
pending indicator. The [native adapter](examples/weakrefs/inspect.c)
installs this client in a small heap type's deallocator.
[Weak associations](docs/weak-storage.md) prove that a promoted reference
prevents collection. Under permanent retirement, callbacks see dead
aliases even while the listener and weak reference remain rooted.

### Struct sequences

[Struct sequences](docs/struct-sequence.md) store a visible tuple prefix
and optional hidden fields. Both kinds hold strong references. The
clients fill a vacant slot and read it back, then promote a borrowed
field so it can outlive the tuple.

### Sequence operations and slices

The [sequence clients](examples/sequence/Proof.v) complete the 20 public
`PySequence_*` names. Concatenation and repetition prefer the relevant
sequence slot. When those slots are absent, the numeric fallback requires
a sequence receiver and, for concatenation, a sequence argument.
`PySequence_Fast` reuses exact lists and tuples. The supplied C error
message replaces a `TypeError` during iterator acquisition only.
[A second conversion](docs/keyed-temporary.md) obtains a fresh result
reference before releasing the first one.

[Slice rules](theories/Runtime/Slices.v) distinguish abstract operations
from concrete list and tuple access. A negative bound reaches the mapping
slot unchanged, while the concrete getters clip it to zero. For
`PyList_SetSlice`, collecting the replacement iterable can mutate the
target before clipping. The proof of `splice_length` relates the lengths
of the original, removed, inserted and resulting segments. The model
records the commit before releasing removed items. `PySlice_New` stores
components without requiring them to be valid indices yet.

[Index normalization](docs/slice-indices.md) covers `PySlice_Unpack`,
`PySlice_AdjustIndices`, `PySlice_GetIndicesEx` and `PySlice_GetIndices`.
The [proofs](examples/slice_indices/Proof.v) track which output slots
are initialized on each exit. They bound the selected indices and count
for either stride direction. The legacy getter can report success with
an exception pending when an input overflows.

### Object representation

The [representation clients](examples/representation/Proof.v) exercise
`PyObject_Repr`, `PyObject_Str`, `PyObject_ASCII`, `PyObject_Bytes` and
`PyObject_Format`. The [runtime rules](theories/Runtime/Representation.v)
include special-method calls, validation of their return types, and exact
string and bytes shortcuts. `wp_ascii` establishes the ASCII range on
success for any receiver. A null format pointer selects the empty format.
`PyObject_Bytes` can call `__bytes__`, while `PyBytes_FromObject` directly
converts the input. The examples also cover `PyByteArray_FromObject` and
`PyBytes_Repr`, including the smart quote choice and byte escapes.

### C strings, Unicode and codecs

- [C string and byte buffer resources](theories/CAPI/CString.v) account
  for the caller's bytes. A C string includes the terminator. A sized
  buffer can contain embedded zeros. The current input contracts require
  initialized storage, including for the sized bytes and bytearray
  constructors.
- [Bounded formatting](docs/os-print.md) covers `PyOS_snprintf` and
  `PyOS_vsnprintf`, including a client that reads the last byte after
  an unchecked call. The last byte is always NUL in this profile.
- [Formatted objects](docs/formatted-objects.md) describe the bytes and
  Unicode constructors, their cursor lifetimes and the differing results
  for `%.0s`. A client takes an exception after releasing the result.
- [Typed Unicode fields](docs/format-fields.md) combine integer and text
  conversions with callbacks. A generated client retries `%R:%S` on the
  same cursor after clearing a rendering error. Its proof follows the
  changed receiver and the release of the temporary on either exit.
- [String-key clients](examples/names/Proof.v) extend attribute, mapping
  and dictionary operations to C names. [The runtime rules](theories/Runtime/Names.v)
  track decoding, temporary reference release, legacy attribute slots
  that receive raw names, and optional output initialization on failures.
- [Unicode operations](theories/Runtime/Text.v) use lists of code points
  for comparison, indexing, substring search, non-overlapping counts,
  prefix and suffix matching, and UTF-8 equality. The binding supplies the
  Unicode identifier tables. Search distinguishes absence (`-1`) from
  failure (`-2`). [Native checks](examples/text/check_text.py) compare
  results with Python operations and test non-BMP characters, embedded NULs
  and isolated surrogates. The CPython proofs cover [ordering](docs/cpython-unicode-compare.md),
  [comparison with ASCII](docs/cpython-unicode-ascii.md) and
  [UTF-8 equality](docs/cpython-unicode-utf8-equality.md) across storage widths.
- [Text transformations](examples/transform/Proof.v) cover splitting,
  joining, partitioning, replacement, percent formatting and translation.
  The client `client_rejoin` splits with an explicit separator and
  releases the temporary list after joining. Under a preservation
  condition on that release, the proof recovers the original text on
  success. The [model](theories/Runtime/TextTransform.v) gives exact
  rules for a subset of percent formatting and stable translations.
- The [CPython UTF-8 constructors](docs/cpython-unicode.md) share one
  decoder specification, including the partial-input path, the empty
  singleton and the construction of diagnostic strings.
  The [UTF-8 view](docs/cpython-utf8-view.md) and
  [cache fill](docs/cpython-utf8-fill.md) proofs distinguish inline,
  cached and newly encoded bytes. The [Latin-1 encoder](docs/cpython-latin1-encoder.md)
  uses the verified [bytes writer](docs/cpython-bytes-writer.md) and
  [growth path](docs/cpython-bytes-resize.md).
- [Codec clients](examples/codecs/Proof.v) exercise built-in encoders and
  decoders, filesystem and locale conversion, named codecs and error
  handlers. [The UTF-8 roundtrip](docs/codecs.md) preserves every valid
  scalar sequence. Surrogate handling depends on the registered error
  handler and on bytes cached by a prior conversion. The model also
  covers ASCII, Latin-1 and little-endian UTF-16 and UTF-32 encoding.
- [Filesystem paths](docs/path-conversion.md) cover `PyOS_FSPath`,
  `PyUnicode_FSConverter` and `PyUnicode_FSDecoder`. The clients
  distinguish a successful transfer from a cleanup request and a
  conversion failure that preserves the old output slot.
- [Locale strings](docs/locale-strings.md) prove UTF-8 surrogateescape
  roundtrips for every NUL-free byte string. The C clients reassemble
  the raw allocation and free both results in their respective domains.
- [Wide characters and UCS4](docs/wide-text.md) use the target's checked
  32-bit signed `wchar_t` representation. The clients cover owned copies,
  caller buffers, size queries and release through `PyMem_Free`.
  The CPython proofs cover [construction](docs/cpython-fromwide.md),
  [wide copies](docs/cpython-widechar.md) and [UCS4 output](docs/cpython-ucs4.md).
- [ASCII comparison and integer scanning](docs/ascii-conversion.md) track
  byte differences, end pointers and `errno`. A C client reads the byte
  where decimal conversion stopped, including the terminating NUL.
- [String buffer loans](docs/string-buffers.md) cover bytes, bytearrays
  and cached UTF-8. The C proofs include a byte load, a store through
  an exclusive loan and an output length read on both API outcomes.
  A CPython proof follows [bytes allocation](docs/cpython-bytes-new.md),
  [view acquisition](docs/cpython-bytes-view.md) and
  [last-reference release](docs/cpython-object-drop.md).
- [Byte escapes](docs/byte-escape.md) use an executable parser for
  `PyBytes_DecodeEscape`. The model separates malformed input, allocation
  failure and the deferred warning for an unrecognized escape.
- [String mutation](docs/string-mutation.md) tracks the strong reference
  in an output slot. The append and resize rules distinguish clearing a
  slot on failure from preserving it, and keep uninitialized positions
  distinct from NULs. CPython implementation proofs cover
  [bytes concatenation](docs/cpython-bytes-concat.md),
  [private and shared bytes resizing](docs/cpython-bytes-realloc.md),
  [Unicode copying and widening](docs/cpython-unicode-append.md)
  and [resizing a shared string](docs/cpython-unicode-resize.md#resizing-a-shared-object).
- [Character maps and encoded objects](docs/charmap.md) cover map
  inversion, lookup and encoding, including the Latin-1 fallback.
  A composed client borrows the default encoding name and decodes
  UTF-8 using it.
- [Stateful UTF decoding](docs/stateful-decode.md) covers incremental
  UTF-7, UTF-8, UTF-16 and UTF-32 input. The rules track the undecoded
  suffix, optional consumed count and byte order, including partial
  updates on failure.
- [Codec registry contracts](docs/codec-registry.md) model search, cache
  invalidation, registration and conversion. The [install client](examples/registry/Proof.v)
  checks the registration status before looking up the new handler.
- [Built-in codec error handlers](docs/codec-errors.md) reuse the clipped
  positions of Unicode exceptions. The [composed proof](examples/codec_errors/Proof.v)
  checks that setting a decode error's end and calling the ignore handler
  gives the clipped resume position on success.

### Calls, comparison and type information

[Type construction](docs/type-spec.md) models all four constructors
taking a `PyType_Spec` and the readiness protocol.

[Type queries](docs/type-info.md) cover slots, associated modules,
cache invalidation and extension layout. One client promotes a borrowed
module and another reads the first byte of a class's private data.

[Introspection](docs/introspection.md) covers directory lookup and
sorting, generic aliases, and the diagnostic name and description of a
callable. One client reads the first byte of a borrowed suffix.

[Call clients](examples/calls/Proof.v) cover `PyObject_CallNoArgs`,
`PyObject_CallObject` and `PyObject_Call`. The invocation relation admits
Python or native callbacks. Given evidence about a selected callback,
[wp_known_callback](theories/CAPI/Calls.v) yields its exact returned object
and post-call world. The `client_invoke_error` proof also tracks finalization
of the result and inspection of the exception indicator. It shares a
[release and inspection rule](theories/CAPI/Discard.v) with the iterator
client.

[Rich comparison](theories/Runtime/Calls.v) handles reflected operations,
`NotImplemented`, identity fallback and truth conversion. Only the Boolean
API shortcuts equality and inequality for identical objects before dispatch.
[The CPython proof](docs/cpython-comparison.md) follows both generated
clients through the public entry points and `do_richcompare` for all
six operators, including reentrant method lookup after `NotImplemented`.
The clients also cover `PyUnicode_RichCompare`, actual type lookup, flags,
names, subtype tests and callback-capable instance and subclass checks.

[Forward.v](theories/CAPI/Forward.v) proves a forwarding rule for arbitrary
fixed lists of integer and pointer parameters, including wrappers that
return `void`. It checks the generated
argument substitutions, stack layout and loads. Its `call_arity` lemma
shows that every reducible Caesium call to a particular function table
entry has the argument count declared by that entry. The pinned frontend
also fails when a direct call supplies arguments beyond the fixed
parameters of a variadic declaration. [Checked variadic calls](docs/variadic.md)
use a separate fixed import for each supported argument signature. The
native libraries use the original Python declarations. A general proof
of the variadic calling convention remains open.
