# Absolute and relative imports

`PyImport_ImportModuleLevelObject` operates directly on a Python name.
`PyImport_ImportModuleLevel` first decodes a UTF-8 C string, then drops
that temporary after the object call. The rules assume an initialized
interpreter with a modules mapping, an attached thread, a clear error
indicator and normal import tracing settings. Both return a strong
reference on success. They preserve the caller's arguments. CPython
accepts the locals parameter but never inspects it in these operations.

## Deciding the absolute name

`Runtime/RelativeNames.v` follows `resolve_name` in CPython 3.13.15
`Python/import.c`. Level zero requires a nonempty string. A positive
level needs a globals dictionary. The resolver consults `__package__`
and `__spec__`. When both supply information it checks equality against
`__spec__.parent` and warns on a mismatch. If neither is available it
warns before reading `__name__`. Membership of `__path__` determines
whether to keep the full fallback name. Its value can be false.
Attribute access, equality, dictionary operations, warnings and temporary
reference releases can all change the world.

The executable `parent` and `ascend` functions implement package ascent,
including an empty name and attempts to go above the root. `parent_prefix`
proves that the removed suffix has no dot. The corresponding
`first_prefix` lemma proves the prefix used by an absolute dotted import
has no further dot, so its recursive import needs just one extra call.

## Loading and selecting

The initial cache lookup, initialization check and second lookup share
the operations of [the module cache](import-cache.md). A miss, a stored
Python `None`, or a replacement during initialization leads to the import
audit and `_find_and_load` callbacks. A loader failure propagates.
The callback effects abstract gathering system search paths, auditing
and executing importlib. They do not guarantee that a successful result
is a module or that it remains in the cache.

Only after loading does the implementation test the fromlist. A truthy
fromlist on an object with `__path__` calls `_handle_fromlist`. Without a
truthy fromlist an undotted import returns the loaded object. A dotted
absolute import imports the first component again. A dotted relative
import looks up the qualified prefix in the cache and raises on a miss.
The model releases the absolute name before the loaded object, then
trims importlib frames on failure.

The generated `client_top` proof specializes the object API to zero level
and three null arguments. Given a nonempty undotted string, its successful
result is precisely the strong reference selected by `obtain`, with both
temporary releases accounted for. Native tests exercise name resolution,
warnings as errors, missing prefixes, re-entry through a `__spec__`
property, and observable audit, loader and fromlist callbacks.

## Retaining values without publishing the root ledger

A level-zero import retains the name with `Py_NewRef` and retains
the selected module once more for the caller. Neither reference
increment has an observable callback effect. Both occurrences still
need independent ownership when names, globals or return values alias.

[CacheSurface](../theories/Runtime/CacheSurface.v) shares the slot
and service definitions of the [counted cache](import-cache.md)
with a [callback-only view](../theories/Runtime/CachePlain.v). The
`lookup_iff` theorem recovers the exact counted result from an
ordinary lookup for any initial ledger. The execution preserves all
callback effects, including the releases, while hiding the ledger
from the public state.

[PrivateReply](../theories/Iris/PrivateReply.v) existentially hides
the ledger of a counted graph. Its copy service obtains the target's
liveness from the input root and returns two independent occurrences.
[Iris.CachePlain](../theories/Iris/CachePlain.v) uses the same
capture, dictionary, mapping, attribute, truth, wait, release and
traceback-trimming services as the counted implementation.

## Rechecking before a direct import

For a nonempty, undotted name and a null fromlist,
[`direct_exact`](../theories/Runtime/DirectImport.v) proves a two-way
equivalence to the ordinary level-zero import relation. This includes
failed imports and the final callback state. The construction follows
`PyImport_ImportModuleLevelObject` in CPython 3.13.15
`Python/import.c`. It uses a logical copy operation for each implicit
`Py_NewRef`.

[`SuccessLoan`](../theories/Iris/SuccessLoan.v) describes an operation
whose successful output carries resources indexed by its input.
In this example `obtain` delivers one name root and one candidate
root on success. On failure the importer has already released every
temporary. The caller's original name stays on loan throughout.

* [Review](../theories/Iris/ImportReview.v) checks initialization and
  looks up the name again. A failure releases the name first, then the
  initial candidate, with the same exception pending. A successful
  identity check keeps the first occurrence and drops the second.
* [Acquire](../theories/Iris/ImportAcquire.v) releases a differing
  second hit before the initial candidate. A clean miss or replacement
  starts [loading](../theories/Iris/ImportLoad.v). A stored Python
  `None` on the first lookup skips initialization and takes the same
  loading path after releasing that lookup result. Auditing runs before
  the loader and can prevent it from running.
* [Selection](../theories/Iris/DirectImport.v) retains the result for
  the caller, then releases the name and candidate in order. The two
  input roots and the output root may all denote the same object.
  Only the failure path trims frames, after cleanup.

[`implement_execute`](../theories/Iris/DirectAssembly.v) assembles
these rules from the cache operations, a copy service, audit and
loader. `realize_execute` shows realizability from that of the individual
operations. This is an Iris implementation of the direct case.
Relative names, dotted names, explicit fromlists and conversion of
a C string still use the general import contracts.

## Counting the retained result exactly

The generic [ledger rules](../theories/Runtime/Ledger.v) compare
two effects. Both must agree on the returned object or exception and
the full callback state, in both directions. One effect also transforms
a multiset of temporary roots and leaves any other occurrences in that
multiset intact. This accounts for aliases without a disjointness
restriction. The rules compose through calls, release lists and cleanup
on either or both exits.

[CacheLedger](../theories/Runtime/CacheLedger.v) derives that comparison
from the existing cache runner and balance proofs. The two views of a
direct import share [the same callback program](../theories/Runtime/ImportSurface.v).
The counted view makes both implicit increments observable to the ledger.
The public view checks the spelling in its input state.
[`public_iff`](../theories/Runtime/ImportLedger.v) proves the counted
execution equivalent to the ordinary object API on the direct profile,
with exactly one additional occurrence of the selected identity on
success. Failure restores the entire initial multiset. The exception
indicator always owns its own occurrence when set.

[`run_direct`](../theories/Iris/ImportLedger.v) realizes this accounting
with Iris root tokens over a fixed, live object pool. The cache, audit
and loader callbacks can change the callback state and select any live
identity. Every release receives its actual pending exception, if any.
The input name token pays for neither of the temporary releases. The
client receives it back independently of the returned root. Clients
that hide the multiset can use `hidden_ok` for this same binding.
The fixed pool covers callback histories over existing identities.
Fresh allocations and physical execution of CPython's import machinery
are outside this proof.

## Linking the generated client

[ImportRunner](../theories/Runtime/ImportRunner.v) computes an answer
and the full callback history. Its `import_ok` theorem characterizes
the direct case, and `accounted_import` recovers all outstanding roots
from that answer and any initial ledger. [The Iris runner](../theories/Iris/ImportRunner.v)
can hand a strong return to the client, release it through the actual
model drop service, or publish it through a handle adapter.

[`direct_spec`](../theories/Iris/ImportResult.v) requires an input
name whose spelling is already known to be nonempty and undotted in
the current world. The [Caesium binding](../theories/CAPI/DirectImport.v)
uses this specification at the fixed level-zero call with three null
arguments. A general `object_api` proof implies this specialization.
This lets the concrete example run with only the supported cases, so
it has no premise requiring an implementation of excluded paths.

[`wp_retained`](../examples/import_level/Linked.v) compares the generated
C `client_top` and an independent logical graph execution against one
runner answer. They agree on the outcome, pending indicator and final
callback state. The caller can release the logical result separately
with `wp_closed`. The physical C result stays owned on success. This
comparison assumes the restricted contract for the C callee. It does
not verify CPython's C import implementation.

## Observable histories

[ImportScene](../theories/Runtime/ImportScene.v) reuses the fifteen
cache scenarios and adds six loading paths. The independent
[expected histories](../theories/Runtime/ImportSchedule.v) record
every temporary release and the cache slot visible to each import
hook. A hook index is the number of earlier cache events. The
[graph example](../theories/Iris/ImportExample.v) starts with one
root for the key and runs the assembled services.
[The generated client](../examples/import_level/Cases.v) receives
the corresponding caller-owned result or pending error for every
scenario.

The native checks exercise these distinctions on the pinned CPython
interpreter.

* A stale object's finalizer can install a replacement before either
  audit or load. An audit hook can install one between the two calls,
  or raise and prevent the loader from running.
* When hashing the name fails on the second lookup, the candidate's
  finalizer sees the same reference count on that name as the caller
  sees in the exception handler. The traceback still holds the hash
  frame at both points. The importer has already released
  its extra reference to the absolute name before the finalizer runs.
* The loader can return the name object itself. The caller receives
  one extra reference in that case and when all cache roles alias the
  input. A stored Python `None` triggers a load. The standard loader
  rejects that blocked import, while a replacement loader can return
  Python `None` as a successful, owned result.

## C strings, decoded names and the exception indicator

`client_top_bytes` forwards a NUL-terminated UTF-8 string with the
same three null arguments and zero level. In the C proof the caller
retains its fractional read permission. The [specialized call](../theories/CAPI/ImportBytes.v)
and the object import share a [world-dependent precondition](../theories/Iris/Precondition.v).
Only the entry premise is checked. An import can change the facts
known about the name while the underlying loan stays valid.

For the [C-string profile](../theories/Runtime/ImportBytes.v), the
decoder may fail. Every successful decode must produce a nonempty,
undotted name in its **resulting** world. The [runner](../theories/Runtime/ByteImportRunner.v)
also checks the ordinary UTF-8 contract. Valid data or evidence that
the strict handler is in force requires an exact encoding match.
On malformed data a replacement handler can run Python, mutate the
cache and supply a usable name. Import failure trims frames before
releasing the outer decoded-name temporary. Decode failure starts
no import and needs no such release.

`client_import_indicator` releases the returned reference and calls
`PyErr_Occurred`. CPython 3.13.15 `Objects/object.c` implements the
public `Py_DecRef` with `Py_XDECREF`, so the same call accepts a null
return and preserves the pending error. The resulting exception-type
pointer is borrowed. It grants no independent lifetime. The native
fixture compares it to the expected type and the current indicator
before returning control to Python.

[The paired proofs](../examples/import_level/ByteClients.v) compare the
generated calls and [an independent counted execution](../theories/Iris/ByteImportRunner.v).
`wp_retained` preserves one occurrence of the selected result, including
when it aliases the decoded temporary. `wp_closed` leaves the input
ledger unchanged and reports the callback state after any result
finalizer. The same
[registered-result cleanup](../theories/Iris/RegisteredResult.v)
serves cache insertion and the direct imports.

[The concrete schedules](../theories/Runtime/ByteImportSchedule.v) cover
all 21 direct-import scenarios with encoded input, plus four cases
specific to the C-string path. A bad byte either raises at decoding
or invokes a replacement handler that installs a value before the first
lookup. A loader exception causes the absolute name to be released,
then the traceback to be trimmed, then the decoded name to be released.
Finally a loader can return an object without putting it in the cache.
In that schedule the first release of the object leaves the caller's
reference alive. Its second release installs the replacement.

[The C examples](../examples/import_level/ByteCases.v) start with no
ordinary Python roots. The C-string loan is separate. `wp_name_alias`
shows that the caller can retain the decoded name itself. `wp_recovered`
rules out an audit or load after the decoder has filled the cache.
`wp_last_owner` observes the finalizer's replacement before the indicator
check. In all 25 cases `wp_case` ends with the ordinary root ledger
empty and any pending exception owned by the indicator. This proof
uses a fixed pool of objects. The schedule supplies the finalizer's
side effect and does not itself establish deallocation.

## When a loader result has one owner

The stronger [lifetime proof](../examples/import_level/Lifetime.v) uses
the same uninstalled-result schedule. It also tracks a weak reference
in the same object graph as the result. The model has a single external
observer, a non-resurrecting finalizer and a successful observation
callback. The cache and its replacement are callback state. Ordinary
roots count the import and observer handles, separate from Python
references used only by the native test harness.

1. [`prepare_bytes`](../theories/Iris/ImportPrefix.v) runs the decoder,
   takes the absolute-name copy, executes the assembled lookup and load,
   then takes the caller's result copy. All four occurrences have their
   own linear root, including when identities coincide.
2. [`drop_temporaries`](../theories/Iris/ByteLifetime.v) releases the
   absolute name, candidate and decoded name in order. A weak lock after
   each drop can still acquire the result. Each probe returns that extra
   reference immediately. Only the caller and the observer have ordinary
   roots left.
3. [`wp_discard_at`](../theories/CAPI/Discard.v) accounts for the last
   result after the C decref and before the indicator check. The
   [observer rules](../theories/Iris/ResultObserver.v) check the remaining
   root multiset and all strong edges, including self-edges and the
   listener. An extra owner or a listener equal to the target would
   invalidate this step. The model permits a last temporary lock during
   finalization. Dropping it leaves the object eligible for retirement.
4. Retirement prevents subsequent weak locks. The
   [listener](../theories/Runtime/ListenerProbe.v) sees no target or
   callback. It returns Python `None`. Its result root, the callback
   root and the weak-reference job root are each released. The proof
   establishes the ordinary `clear_weakrefs` relation for this profile.
   Finally `wp_retired_pair` releases the external observer and leaves
   an empty root ledger with both identities retired.

The native fixture records that `__del__` can reach the result through
the weak reference. The weakref callback then sees both fields cleared
and the replacement already installed in `sys.modules`. The proof uses
the C API import and decref contracts. It models the finalizer's cache
write as a supplied transition. It proves the associated graph updates
without verifying CPython's importer or destructor bodies.

## A finalizer can rescue the first result

`client_repeat_import` checks the first import's indicator. An exception
returns null immediately. On a clear indicator the client imports the
same byte spelling again. The [general rule](../examples/import_level/Proof.v)
chains the close and the new import, requiring the second input contract
in the state **after** the first result is released. Either call may
raise. [`wp_then_clear`](../theories/CAPI/ThenClear.v) proves the
pointer test and both exits for any pair of compatible unary clients.

The [rescue example](../examples/import_level/Rescue.v) specializes this
rule's control flow to a loader returning an uninstalled object. The
object's finalizer puts it in `sys.modules` using the key captured at
load time. The [callback schedule](../theories/Runtime/ImportRescue.v)
assigns distinct logical identities to the two decoded names and
identifies them by spelling. Only the first import audits and loads.
The second reads the cached object, inspects its specification and
confirms the hit. It returns a fresh reference to the same object.

The [graph proof](../theories/Iris/ImportRescue.v) starts with just the
mapping rooted. It saves the loader's key independently of both name
temporaries. At the first loss of the last strong reference, the
observer can promote the still-live object. [`give_slot`](../theories/Iris/EdgeInstall.v)
transfers the key and the promoted value into the mapping as strong
edges. Publication admits no callback between the two transfers.
Reachability now follows from the mapping alone.

`wp_reimport_eviction` supplies a continuation for an actual C decref
of the second result. The cache still holds the object at that point.
The [external eviction](../theories/Iris/RescueEviction.v) transfers
the two edges back to temporary roots, makes the miss visible and
releases the key before the value. Weak notification now runs once.
After closing the observer the ledger again contains just the mapping
root. The model assumes a finalizer that runs once and an observation
callback that returns normally. The graph continuation models the
external eviction separately from the C client's execution.

The native fixture tests failure of either import and checks the rescue
path with an actual `__del__`, a `__spec__` property and a weakref
callback. Dropping the second result keeps the weakref live. Deleting
the cache entry clears it without repeating the finalizer.
