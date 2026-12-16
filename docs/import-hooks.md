# Import hooks and reload

These four contracts target CPython 3.13.15 with an initialized
interpreter, attached thread and clear error indicator. A successful
result supplies one strong reference. The callbacks in the runtime
model can enter Python or call back into a native extension.

## The result of a high-level import

`PyImport_Import` creates an empty list and looks up the current frame's
globals. With a frame it reads `globals["__builtins__"]`. Without one it
imports `builtins` via the [level-based API](import-level.md) and
constructs a fresh globals dictionary.

Dictionary builtins use item lookup for `__import__`. A failure becomes
`KeyError("__import__")` even when a dictionary subclass raised another
exception. Other builtins objects use attribute lookup. The hook gets
the requested name, the same globals twice, the initially empty list and
level zero. The old comment before `PyImport_Import` in `Python/import.c`
mentions a dummy list containing `"__doc__"`. The actual call uses the
list from `PyList_New(0)`.

A successful hook result is released before reading the full name from
the [module mapping](import-cache.md). Its finalizer can even install the
returned value. Absence raises `KeyError`. The `imported` lemma exhibits
that lookup and the ordered releases of globals, builtins, the hook and
the list. It makes no claim the mapping stays unchanged through cleanup.

`PyImport_ImportModule` decodes its C string as UTF-8 and runs the same
operation. `PyImport_ImportModuleNoBlock` first invokes the
[warning protocol](warnings.md) for the 3.13 deprecation. Turning that
warning into an error prevents even the name decoding. On success this
entry has the ordinary import behavior, including potential blocking.

## Assembling the high-level import

[Runtime/HookBody.v](../theories/Runtime/HookBody.v) separates the
effects needed for the high-level call. Projecting the full hook model
gives the original object and UTF-8 relations by definitional equality
(`import_exact`, `bytes_exact`).

[LoanStage](../theories/Iris/LoanStage.v) handles a common ownership
pattern. A borrowed input stays live across setup and use. If setup
fails, its enclosing resources must be released. If it succeeds, the
newly acquired resource joins that cleanup on either outcome of use.
[HookBody](../theories/Iris/HookBody.v) applies this to the owned
globals and builtins. A successful lookup adds the callable to the
cleanup list. [HookCall](../theories/Iris/HookCall.v) lends one globals
reference for both argument positions and discards a successful hook
return before reading the mapping. A hit containing Python `None`
is an ordinary owned result. Only a clean miss constructs a new error.

[HookPublic](../theories/Iris/HookPublic.v) publishes both results
through the language-independent handle protocol. The byte entry
releases the decoded name last. These proofs require contracts for
environment selection, hook lookup, invocation, mapping lookup, error
construction and reference disposal, including their effects on
reentry. They establish the composition at the API boundary. They do
not verify the C implementation of each primitive.

## Counting temporary references

[HookFrame](../theories/Runtime/HookFrame.v) proves both acquisition
orders equivalent to their branches in `environment`. Its
[Iris rule](../theories/Iris/HookFrame.v) releases the first temporary
on failure and returns two independent references in the same order
on either success path. [HookFetch](../theories/Runtime/HookFetch.v)
identifies the builtins lookup with a choice between ordinary
attribute access and checked dictionary access. The
[lookup proof](../theories/Iris/HookFetch.v) uses the existing diagnostic
rule to replace every dictionary failure while the original indicator
is still owned.

[HookLedger](../theories/Runtime/HookLedger.v) relates a counted and an
ordinary interpretation, assuming the corresponding laws for their
primitives. For any initial multiset of strong references, `name_iff`
proves the same result and callback state in both directions. Success
adds just one occurrence of the object read from the cache. Failure
adds no ordinary occurrence, with the exception accounted for separately
by the indicator. The proof counts aliases individually, including the
case of a hook returning its own globals or the name. `track_bytes`
also accounts for a decoded-name temporary.

## Executing a registered hook

[HookProgram](../theories/Runtime/HookProgram.v) takes a callback state
and a fixed set of object identities. `Current` reads and retains the
frame globals. `Native` delegates to the standard builtins import and
fresh-globals callbacks. Each profile selects one of those two routes
for environment acquisition. The dictionary test runs in the state
after acquisition. The [runner](../theories/Runtime/HookRunner.v)
uses the ordinary [cache lookup](import-cache.md) after disposing of
the hook result. `counted_iff` characterizes its complete final state
and multiset of outstanding occurrences.

[RegisteredHook](../theories/Iris/RegisteredHook.v) realizes those
steps with a graph, an exact root ledger and an exclusive callback-state
cell. [RegisteredError](../theories/Iris/RegisteredError.v) transfers
the exception root, including when the old and new identities coincide.
[RegisteredCall](../theories/Iris/RegisteredCall.v) gives the same
entry a public interface hiding the ledger, or an exact execution rule
retaining it. The [execution theorems](../theories/Iris/HookRunner.v)
return the name loan and the distinct result occurrence on success.
`execute_closed` then drops that occurrence, preserving all caller
roots and any pending indicator.

The executable profile requires every returned identity and raised
exception to be live in the chosen pool. A name decoder and the Python
callbacks are supplied as programs. The generic runner does not infer
that these callbacks meet the full Python API contracts. In particular,
using the byte entry as `PyImport_ImportModule` also requires a
conforming UTF-8 decoder.

## Connecting the runner to the client wrappers

[HookRefinement](../theories/Runtime/HookRefinement.v) spells out the
seven primitive obligations. Every transition implemented by a
primitive must preserve the result and final world allowed by its
public counterpart. These one-way inclusions suffice for
[exporting the Iris contracts](../theories/Iris/HookRefinement.v).
The byte entry has one additional inclusion for UTF-8 decoding.

[The Caesium contracts](../theories/CAPI/HookBody.v) for a projected
model are equivalent to the original C API specs. The
[linked client proofs](../examples/import_hooks/Linked.v) use the
stronger program-specific contract when the callback outcomes are
known. For each generated wrapper, they establish agreement on the
result and final state with an independent execution of the graph
interpreter. The C and logical executions are separate. The proofs
assume that the imported C symbol obeys its specified behavior.
One-way inclusion alone would not justify predicting a single outcome
from a nondeterministic C contract.

## Reentry and aliasing examples

[HookScene](../theories/Runtime/HookScene.v) supplies a finite callback
state. [HookSchedule](../theories/Runtime/HookSchedule.v) checks the
complete trace for thirteen object-entry scenarios and five byte-entry
scenarios. They cover both environment routes, errors before and
during the call, absent and explicit `None` entries, and an error raised
by a key's `__hash__`. In the clean miss case the table is released
before constructing the new error. On a failed probe, table release
runs under the existing error.

[The Iris examples](../theories/Iris/HookExample.v) start each object
call with one name root and each C string call without any ordinary
roots. [The generated clients](../examples/import_hooks/Cases.v) and
[the native regression](../examples/import_hooks/check_import_hooks.py)
share two cases of particular interest.

* An attribute supplies a temporary callable. The hook result installs
  an object in `sys.modules` during its finalization. The lookup keeps
  a reference to this object. The callable then replaces the entry
  during cleanup, followed by release of the fromlist. The original
  object reaches the caller and its weak reference expires when the
  caller drops it.
* A callable dictionary is simultaneously the frame globals, builtins,
  import hook, key and cache value. The object call ends with two
  separate roots for that identity. Closing the returned occurrence
  preserves the input loan.

The callback history models the effects of dropping a reference.
The fixed graph keeps reserved identities live throughout the model.
The weak references in the native test check actual destruction.

## Reloading and releasing the temporary

`PyImport_ReloadModule` first calls the equivalent of
`PyImport_GetModule("importlib")`. Only a clean miss triggers an ordinary
high-level import. The operation calls the resulting object's `reload`
method and then releases the local reference.

[The reload profile](../theories/Runtime/HookReload.v) projects the
cache, fallback import and method call out of the full API. Library
acquisition, reload and import followed by reload are definitionally
equal to the corresponding public operations. [LookupOr](../theories/Iris/LookupOr.v)
forwards the cache hit with its original ownership. [LoanFrame](../theories/Iris/LoanFrame.v)
accounts for the long-lived identifier for `importlib`. This reference
can sit beside the input or inside the runtime state and must be
returned in either case. The [Iris composition](../theories/Iris/HookReload.v)
also keeps the library live across the reload call, including when it
aliases the caller's module or the returned value.

[ReloadProgram](../theories/Runtime/ReloadProgram.v) combines the
registered cache and hook implementations. Its [runner](../theories/Runtime/ReloadRunner.v)
performs the initialization check and second cache probe from
`PyImport_GetModule` before deciding whether to import. A cached
`None` reaches method dispatch. A replacement during initialization
produces a clean miss, so the fallback runs from the state after
retiring both candidate references. An error skips fallback and
method dispatch altogether.

[The counted interpreter](../theories/Iris/ReloadRunner.v) supports
both a direct call and the composition with an earlier high-level
import. The static identifier root is part of the hidden runtime.
The exact execution rules make that occurrence explicit and retain it
alongside the input. On success each rule issues just one additional
root. Closing the result of the composed call recovers the initial
ordinary ledger on both outcomes.

`client_import_reload` composes import and reload. The reusable
`CAPI/WithTemporary.v` rule instantiates the Iris temporary-reference
protocol for the generated branch, loads, stores, calls and return.
A null first result bypasses reload. A successful import is released
even if reload raises, and a successful reload can alias that temporary.

[ReloadScene](../theories/Runtime/ReloadScene.v) distinguishes the
interned importlib key from the temporary decoded by fallback.
[ReloadSchedule](../theories/Runtime/ReloadSchedule.v) checks nine
scenarios both directly and after importing the receiver.
[ReloadCases](../examples/import_hooks/ReloadCases.v) applies each trace
to the generated C wrappers and [the graph](../theories/Iris/ReloadExample.v).
When the method raises, both the library and the earlier import
temporary are released with that exception pending. The shared-object
case removes both cache entries during the method and returns the
module itself. Two temporary occurrences are released and one strong
result reaches the caller.

The native test installs custom builtins in a fresh frame and checks
lookup failures, argument identity, finalization, warning priority,
reload fallback and weak-reference expiry. A `__spec__` getter that
replaces its own library triggers fallback after the old library is
released. A cached `None` and a raising getter both bypass fallback.
The separate `embed.c` check imports `sys` with no current Python
frame.
