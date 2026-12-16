# The interpreter's module cache

The five module-cache entries assume an initialized interpreter, attached
thread, and installed modules mapping. The CPython implementation in
`Python/import.c` uses the interpreter's stored mapping. Rebinding an
attribute called `sys.modules` does not by itself establish a replacement
for that stored mapping.

| Entry | Successful result |
| --- | --- |
| `PyImport_GetModuleDict` | Borrowed modules mapping, pending error preserved |
| `PyImport_GetModule` | Strong reference on a hit, clean null on a miss |
| `PyImport_AddModuleRef` | Strong reference to an existing or newly installed module |
| `PyImport_AddModuleObject` | Borrowed reference after a weak-reference liveness check |
| `PyImport_AddModule` | The same borrowed operation with a UTF-8 name |

## Callbacks during lookup

The exact dictionary path in `Objects/abstract.c` propagates a key
comparison exception, including `KeyError`. Other mappings may report a
miss via `KeyError`. The model temporarily retains the mapping while
performing the lookup. A cached Python `None` is a real strong result
from `PyImport_GetModule`.

For another object, CPython 3.13.15 reads `__spec__` and checks the truth
of `_initializing`. A true value invokes the import lock helper. The
runtime then looks up the name again. A replacement or removal gives a
clean miss. This can happen without a second thread because an attribute
lookup or truth test can mutate the cache. The `revalidated` lemma shows
that a successful non-`None` result appeared at both lookups. An error in
initialization or revalidation drops the original reference and invokes
the traceback trimming effect.

## Addition

The insert path reuses the module model's constructor and the ordinary
item-write operation. An existing module is reused. A nonmodule value is
released before constructing a replacement. Dotted names do not require
the construction of intermediate packages. A mapping can ignore a write,
so the borrowed entry creates a weak reference, drops the temporary strong
reference, and checks whether the target survived. A dead target reports
an error. The strong entry can return its own reference directly. A later
mutation requires a fresh proof of liveness before promoting any borrow.

## A checked fallback

The reusable `Iris/OptionalObject.v` and `CAPI/OptionalObject.v` rules
separate a nullable strong-result protocol from the test of the exception
indicator. `client_get_or_add` returns a hit directly, including Python
`None`. After a null pointer it calls `PyErr_Occurred` and propagates a
pending exception. Only a clean miss calls `PyImport_AddModuleObject`,
then `Py_XNewRef` acquires the result in the same world. The proof
requires pointer-test capabilities for owned objects and the pending
exception type.

The native test installs temporary entries in the module table. It covers
replacement from a `__spec__` property, removal from a truth callback, a
lock-helper call, a failing key, invalid UTF-8 and the distinct behavior
of lookup and addition on a nonmodule. Its adapter promotes every borrowed
result returned to ctypes.


## Classifying an entry without retaining it

[client_module_status](../examples/import_cache/import_cache.c) calls
`PyImport_GetModule` and returns 1 on a hit, 0 on a clean miss and −1
with the same pending exception on failure. The generated C body uses
the [shared classifier](../theories/CAPI/OptionalStatus.v). Its
[language-independent rule](../theories/Iris/OptionalCheck.v) admits
a world-changing release of the returned reference. The checked
operation also specializes to propagating presence in the public
lookup model when the discard effects agree.

[CacheStatus](../theories/Runtime/CacheStatus.v) proves both directions
between the effect and the following cases. Every lookup includes its
own release of the temporary reference to the mapping.

| First observation | Later event | Additional reference handling | Status |
| --- | --- | --- | --- |
| Miss | No second read | None | 0 |
| Stored Python `None` | No second read | Client releases the stored value | 1 |
| Other object | Same identity at recheck | API releases the second occurrence, then the client releases the first | 1 |
| Other object | Removal | API releases the first occurrence | 0 |
| Other object | Replacement | API releases the replacement, then the first occurrence | 0 |
| Error | No second read | Original error propagates | −1 |
| Other object | Initialization or recheck error | API releases the first occurrence with the error pending, then trims the traceback | −1 |

[CacheReplay](../theories/Runtime/CacheReplay.v) specializes the proof
when each relevant observation has a known result in its own world.
The releases can still have several possible outcomes. In particular,
[wp_replaced](../examples/import_cache/Rechecked.v) proves a clean miss
even when the first object's finalizer installs a third entry. The
native test observes the replacement's reference count during this
finalizer. A separate hash callback removes the first object and raises
during the second read. The test checks that the finalizer ran and that
the same exception reached Python.

These are client proofs under the module-cache and release contracts.
The effects of initialization, foreign calls and finalizers remain
parameters of that model.

## A nested initialization check

An [optional scope](../theories/Runtime/OptionalScope.v) releases a
temporary only when the lookup returned a strong reference. The
[Iris rule](../theories/Iris/OptionalScope.v) keeps the input loan
separate from the temporary. A miss can supply a default such as false.
An error acquiring the temporary bypasses both the body and the release.
Once acquired, the temporary is released on either exit of the body
while preserving its result and pending exception.

[CacheInitialization](../theories/Iris/CacheInitialization.v) constructs
the initialization binding from two such scopes. The outer one reads
`__spec__`. The inner one reads `_initializing` and runs the truth
test. The implementation releases the flag first and the specification
second. A true result triggers a call to the wait helper with the name.
The implementation releases any returned object before returning the
name and module loans. All three references can be
aliased. The proof counts a separate ownership resource for each
successful acquisition.

[CacheAccess](../theories/Runtime/CacheAccess.v) and the
[generated client specializations](../examples/import_cache/Callbacks.v)
reduce a known execution to its individual primitive effects, evaluated
at each callback's actual entry state. The native tests exercise the
order used in `Python/import.c` and `Objects/moduleobject.c` of CPython
3.13.15. In the success case the flag finalizer installs a transient
entry, the specification finalizer restores the original through a weak
reference, and the wait result's finalizer installs a replacement.
The original stays alive until the second lookup has observed the
change. Two other runs cover a helper that removes the entry then
raises, and a truth test returning an invalid type. The latter reaches
the releases with a pending error and never calls the wait helper.

## A logical implementation of lookup

[CacheAssembly](../theories/Iris/CacheAssembly.v) derives the public
`PyImport_GetModule` contract from nine smaller bindings. It takes an
input loan and an optional publisher to adapt the logical identities to
the calling convention.

* [CacheTable](../theories/Iris/CacheTable.v) captures a strong reference
  to the installed mapping. It selects the exact dictionary or generic
  mapping service at the current state and releases the captured mapping
  on both exits. Each service only needs to support its own branch.
* [CacheInitialization](../theories/Iris/CacheInitialization.v) uses
  separate specification and flag lookups, truth testing and the wait
  helper. A cache miss or a stored Python `None` skips this stage.
* [CacheConfirm](../theories/Iris/CacheConfirm.v) reads the current table
  again. [CacheRetirement](../theories/Iris/CacheRetirement.v) returns the
  first occurrence only on identity, releases it on removal, and releases
  the second before the first on replacement. On failure it releases the
  original with the exception pending, then calls the trimming service.
  [CacheConfirmation](../theories/Runtime/CacheConfirmation.v) proves both
  directions of the corresponding trace decomposition.

The [logical classifier](../theories/Iris/CacheClassifier.v) runs this
implementation through the same test, indicator probe and release
protocol as the generated client, using logical identities for handles.
It derives the same `status_trace`. With realizability of each primitive,
`execute_classify` yields a witness and the post-call resources by an
Iris update. This proves a property of a composed implementation in Iris.
Linking it to a concrete foreign entry would also require a proof about
that entry's calls, handles and memory.

## Exact root accounting

A [cache program](../theories/Runtime/CacheProgram.v) gives executable
callbacks over a state of the runtime author's choice. Their state can
include the current mapping, entries, reentrant changes and a history.
The [lookup profile](../theories/Runtime/CacheProfile.v) embeds those
callbacks in the larger cache signature. Its scope is lookup only.
Operations outside that fragment, such as module creation and encoding,
have no transitions in this instance.

[CountedTransition](../theories/Iris/CountedTransition.v) keeps the
authoritative multiset of strong roots separate from the occurrence
owned by the pending-exception slot. The same identity can fill several
roles. A transition can consume one input, issue an independent result,
and change the pending exception in one Iris update.
[RegisteredReply](../theories/Iris/RegisteredReply.v) uses that rule to
interpret scalar, strong and optional replies over the same store.

The state used by [RegisteredStorage](../theories/Iris/RegisteredStorage.v)
between capture and lookup includes one extra occurrence of the mapping.
The query records that already-held occurrence in its output multiset.
The ordinary release binding consumes it after the query, even when the
query raised or installed another mapping. The original unindexed rules
are the case where the two store predicates coincide.

[RegisteredCache](../theories/Iris/RegisteredCache.v) discharges every
primitive and proves the public lookup contract for any supported program
and compatible loan and publication bindings. Its classifier returns the
trace, the exact post-call multiset and the input occurrence. The graph
reserves a fixed pool of identities. Each callback must use live
identities from that pool for its results and exceptions. The mutable
table and callback state are tracked separately from object records.
This profile models changes of membership and ownership without physical
allocation or reclamation.

### Balance and agreement

[CacheBalance](../theories/Runtime/CacheBalance.v) proves conservation
for every execution of this profile. A successful hit adds precisely one
occurrence. A miss or error adds none outside the pending-exception slot.
The classifier consumes any hit, so its final multiset outside that slot
equals its input multiset in all three cases. The argument uses multiset
arithmetic, including when the key, mapping, result or one of the
temporaries are the same object.

[CacheRunner](../theories/Runtime/CacheRunner.v) computes the answer and
the final callback state and proves both directions of agreement with
the runtime relation. [CacheObservation](../theories/Runtime/CacheObservation.v)
shows that this computation is independent of the caller's surrounding
root multiset. This property uses the callback interface of the profile.
A callback can observe the table and its own state, but cannot inspect
the proof's auxiliary multiset.

[wp_agreement](../examples/import_cache/Execution.v) compares the
generated C classifier under the API contracts with the
[Iris graph execution](../theories/Iris/CacheExecution.v). Starting from
the same callback state with separate root multisets, they agree on the
integer code, pending exception and final callback state. Each recovers
its own original multiset outside the exception slot. This is agreement
between two runs under a common model. The C run still assumes the API
entry contracts.

### Concrete executions

[CacheScene](../theories/Runtime/CacheScene.v) defines fifteen cases and
[CacheSchedule](../theories/Runtime/CacheSchedule.v) checks the full
sequence of calls, releases and pending errors by computation.
[run_case](../theories/Iris/CacheExample.v) constructs the graph and
executes the implementation with one external root for the key.
[wp_scenario](../examples/import_cache/Scenarios.v) gives the corresponding
generated C client result and the independently allocated graph state.

| Cases | Result | What the schedule checks |
| --- | --- | --- |
| Empty, stored Python `None` | 0, 1 | Both skip initialization. Only the stored value needs a release. |
| Missing specification or flag | 1 | An absent flag still requires release of the specification. |
| Table as member, all results equal the key | 1 | Each occurrence gets its own release. |
| Replacement, removal, redirected mapping | 0 | Revalidation uses the current entry and selects a route afresh. |
| First or second lookup failure | −1 | Only the second reaches original-object release and traceback trimming. |
| Specification, flag, truth or wait failure | −1 | Only successfully acquired temporaries need releasing. |

The native fixture checks both alias cases against reference counts.
In the second case a string subclass serves as key, cached value,
specification, truth operand and wait result. The redirected mapping
is a model case. Updating the Python attribute `sys.modules` would
not suffice to redirect CPython's installed mapping.

### Eviction during insertion

In CPython 3.13.15, `Python/import.c`'s `import_add_module` releases a
nonmodule lookup result, constructs a module and writes it into the
mapping. Replacing the old entry can run its destructor. Even a
successful write allows the destructor to remove the new module.
[CacheInsertion](../theories/Runtime/CacheInsertion.v) describes this
path without assuming membership after the write. This lookup uses
the caller's access to the mapping. The extra table root in the
`PyImport_GetModule` profile above is specific to that lookup.

`PyImport_AddModuleRef` can transfer the strong result to its caller
even after eviction. To obtain a borrow, `PyImport_AddModuleObject`
creates a callback-free weak reference and drops its strong module
occurrence before locking the target. The temporary weak reference
must be released on either outcome. A live target supplies another
temporary strong occurrence, which also needs releasing.
[CacheBorrow](../theories/Runtime/CacheBorrow.v) proves the exact
success and failure alternatives. The `tracks` premise ensures that
the weak reference still describes the original target or its death.
The separate `retained` premise ensures that the target remains
available after the last temporary release. A successful lock by
itself only establishes liveness at the time of the lock.

[The Iris service](../theories/Iris/CacheBorrow.v) composes the
strong insertion, weak-reference operations, releases and error
service. [BorrowExport](../theories/Iris/BorrowExport.v) uses the
final liveness proof when publishing a borrowed handle.
[CacheWeakReplay](../theories/Runtime/CacheWeakReplay.v) and
[the generated clients](../examples/import_cache/Borrowed.v)
specialize the public contracts to the outcomes of this reentrant
write. The client that retries after a miss promotes a successful
borrow immediately.

The native `check_reentrant_add` fixture uses a destructor that pops
the newly written entry, records a weak reference, and optionally
keeps a separate owner. With no owner, both borrowed APIs and the
retrying client raise `RuntimeError`. With an owner they succeed
despite the empty cache. The strong API succeeds in both cases.
The fixture drops the owner and then the owned client result, checking
the object's lifetime through the weak reference. It uses the
`__spec__` hook on the retry path to trigger a clean miss before the
reentrant insertion.

### Checking the weak-reference handoff against the graph

[WeakHandoff](../theories/Runtime/WeakHandoff.v) recovers the
association from a new or reused weak reference. Its
[Iris counterpart](../theories/Iris/WeakHandoff.v) consumes one
temporary weak root and issues a target root only on a hit. Both
branches specify the full root multiset.
[CacheWeakGraph](../theories/Iris/CacheWeakGraph.v) keeps a fraction
of the callback-free record and a persistent fact about its historical
target. A separate owner lets the proof drop the temporary module
root and reacquire the target. Without such an owner, the proof uses
the module record, absence of incoming strong edges and absence of
roots to retire the module. The registry association survives, but
the target now reads as dead.

[CacheRelease](../theories/Runtime/CacheRelease.v) gives a restricted
release model for the interval following the mapping write. It records
whether losing the temporary owner will retire an ordinary object.
The decision stays the same across weakref creation in the example.
Weak references remain registered, and there are no further callbacks
during these releases. Under these conditions the model discharges
both `tracks` and `retained`. A weak lock that succeeded means the
first release left the target in place. After the weak root closes
the last temporary release therefore makes the same decision.
The general [transfer rules](../theories/Runtime/CacheWeakGraph.v)
also admit other release services.

[CacheOwners](../theories/Iris/CacheOwners.v) constructs the graph
after eviction, with a caller-owned key, a temporary strong module
result and a weak reference owned by the observer. It runs both
choices of independent ownership. When the module lives, the proof
promotes the borrow before dropping the keeper, checks the target again,
then drops the client result. Both runs finish with only the key and
the observer's weak reference rooted and a permanent tombstone for
the module.

[wp_owners](../examples/import_cache/Owners.v) combines that independent
graph run with the generated retry client. It assumes a clean miss and
a successful strong insertion reaching this graph. The graph run reuses
the observer's weak reference. The C contracts also allow fresh
allocation. Every permitted choice agrees on the result and the
module's liveness at return. Only the independent graph execution
performs the subsequent release of the client result. This profile
excludes allocation failures in weakref creation. The general
`borrow_failure` rule above covers that branch.

### Byte names and the last release

`PyImport_AddModule` and `PyImport_AddModuleRef` first call
`PyUnicode_FromString`. Decoding can fail before any module operation
or temporary release. Both calls release a successfully decoded name
on all subsequent exits. If assignment raises, the fresh module is
released first, then the name, both with that exception pending.
[CacheBytes](../theories/Runtime/CacheBytes.v) describes the two
cases and [DecodedLoan](../theories/Iris/DecodedLoan.v) composes
an input loan with an owned temporary and its cleanup.
[The two exports](../theories/Iris/CacheBytes.v) instantiate this
composition for strong and borrowed publication. The strong occurrence
is held across the name release. The borrowed publication requires
an additional liveness proof after releasing the name.

[CacheNameRelease](../theories/Runtime/CacheNameRelease.v) proves
that liveness property for the restricted graph profile. Releasing a
different name can retire only the name. Even if the model allowed the
name and result identities to coincide, a successful borrow has already
survived the same release decision in the same state.

[ByteNames](../examples/import_cache/ByteNames.v) verifies both
generated byte-name clients on malformed input with a strict handler,
on successful decoding and on assignment failure. The native test
places a conflicting key in the dictionary and raises on the second
comparison, at assignment. The original exception, entry and reference
count of the nonmodule survive. Another test temporarily rebinds
`strict`, verifies that the replacement name determines the cache key
for invalid UTF-8, and restores the handler in a `finally` block.

### Building a strong insertion service

[CacheInsert](../theories/Iris/CacheInsert.v) derives the strong
`add_ref` operation used by both byte-name exports and the borrowed
object-name service. It borrows the installed table across lookup,
possible release of a nonmodule, allocation and assignment. Its
closing obligation restores the outer runtime on success and failure.
A permanently held mapping satisfies this obligation without adding
a new root. The lookup selects the same exact-dictionary and general
mapping routes as `PyImport_GetModule`, whose separate table retention
rule still applies there.

[CacheCreate](../theories/Iris/CacheCreate.v) checks for a module in
the state left by lookup. An existing module transfers its extra
lookup occurrence directly. On a nonmodule hit the proof releases
that occurrence before constructing the replacement. Assignment
still targets the original table. The shared
[return-or-drop rule](../theories/Iris/ReturnOrDrop.v) transfers the
new occurrence to the caller on successful assignment and releases
it with the assignment exception pending on failure. The rule keeps
the table and key loans separate from that occurrence, including
when identities coincide. The composed logical binding is realizable
whenever the primitive bindings are realizable.

### Counted implementation of the strong byte-name API

[CacheBuilder](../theories/Runtime/CacheBuilder.v) and
[CacheBuilderRun](../theories/Runtime/CacheBuilderRun.v) define an
executable profile for `add_ref` and `PyImport_AddModuleRef`. It
uses the same callback and reference bookkeeping as lookup, with
a borrowed table and separate name decoding, construction and
assignment callbacks. A successful constructor must establish an
initial module namespace with the requested name, an absent file
entry and the other initial fields. A successful decoder must justify
the text stored for the name and the UTF-8 relation under the
applicable handler. The opaque model of constructor identity admits
a reserved pool of object identities. It leaves physical allocation
and address freshness to an implementation proof.

[Accounted](../theories/Runtime/Accounted.v) relates a program on
callback state to an effect over that state and a multiset of roots.
It accounts for one optional consumed occurrence and one optional
result, framing all other occurrences. Its composition, cleanup and
return-or-drop rules apply even when a result aliases an input.
The pending exception has a separate slot.

[RegisteredBuilder](../theories/Iris/RegisteredBuilder.v) uses the
counted graph and a pinned interpreter mapping to implement strong
insertion. [BuilderBytes](../theories/Iris/BuilderBytes.v) exposes
the full strong API for input and result representations satisfying
the loan and publication protocols. [BuilderExecute](../theories/Iris/BuilderExecute.v)
executes those bindings and accounts for an optional final caller
release. The [generated C proof](../examples/import_cache/Built.v)
compares the implementation with a client verified against that API.
Both obtain exactly one extra occurrence on success or retain the
pending error with no ordinary result occurrence. The separate
implementation run can release its result while the C caller retains
its own. The two runs may start with different multisets of roots.

### Concrete insertion schedules

[CacheInstallScene](../theories/Runtime/CacheInstallScene.v) populates
the builder with a one-entry mapping, two module identities and a
reserved namespace for construction. [CacheInstallChecks](../theories/Runtime/CacheInstallChecks.v)
checks fourteen executions by computation, including every callback
and release.

| Cases | What the schedule checks |
| --- | --- |
| Absent, existing | Only absence triggers construction. |
| Removed hit | A general mapping removes the hit before returning its strong occurrence. |
| Nonmodule, Python `None` | Both lose their extra lookup occurrence before construction. |
| Key or table as value | The lookup occurrence is released independently of the decoded name or table loan. |
| Replacement, eviction | The new module is still returned when a successful assignment leaves a different value or no entry. |
| Invalid input, replacement handler | The same invalid byte either fails immediately or resolves to a usable name. |
| Lookup, allocation, assignment failure | Each releases only the temporaries obtained so far and retains the original error. |

[The graph fixture](../theories/Iris/CacheInstallExample.v) starts
with only the table rooted. It executes the service and closes the
result. [wp_install](../examples/import_cache/Installations.v)
specializes the C proof to every schedule, retaining the result on
the C side. The native cases also exercise a one-character Latin-1
key reused as the decoded name, the mapping returned by its own
lookup and a destructor installing a different module during assignment.
The general mapping and allocation-failure schedules are model cases.

## Looking up a name while holding the added module

[client_add_then_get](../examples/import_cache/import_cache.c)
takes a byte name and a separate Python key. It obtains an owned
module with `PyImport_AddModuleRef`, calls `PyImport_GetModule`
while that module is alive, and releases the first occurrence before
returning the second result. The key may compare equal to the decoded
name and still call arbitrary code when hashed.

[AddThenGet](../theories/Runtime/AddThenGet.v) distinguishes an early
failure, a hit, a clean miss and a lookup error. In the last case the
final release runs with the lookup error pending. The two operations
can use different views of the same mapping. They need no assumption
that its contents stay fixed. The language-independent
[optional result rule](../theories/Iris/OptionalTemporary.v) keeps
both argument loans and any second root, including an alias of the
first. [NextTemporary](../theories/CAPI/NextTemporary.v) handles the
two C locals and the branch on the first result. The
[generated client proof](../examples/import_cache/Proof.v) uses
the [C specialization](../theories/CAPI/AddThenGet.v).

The [native tests](../examples/import_cache/check_import_cache.py)
evict the added module in `__hash__`. A weak reference observes that
the C temporary survives a second lookup when the mapping now
contains another module. Reinstalling the same object returns a
reference that survives both the C release and a subsequent removal.
Other cases cover Python `None`, a clean miss, and invalid UTF-8
which fails before calling the key. The same `KeyError` escapes
whether the failing callback deletes its local module reference or
keeps it. In the first case the C release clears the weak reference.
In the second the traceback keeps the local alive until
`traceback.clear_frames`. A balanced C reference count alone cannot
establish the object's destruction time.

### One counted implementation for both services

[Runtime.CachePair](../theories/Runtime/CachePair.v) relates the two
mapping protocols. The same query runs on the same callback state.
For `PyImport_GetModule` the runtime retains a mapping occurrence
before querying and releases it afterward. For
`PyImport_AddModuleRef` the interpreter lends its mapping. The
`shared_lookup` theorem replaces the former query with the latter
when the extra occurrence and cleanup are made explicit.

The `project_ok` rule removes the root multiset from execution when
it cannot affect callback choices. This permits a single executable
`run_both` over ordinary callback state. For any initial multiset,
`both_ok` recovers the exact final multiset, adding only the optional
result occurrence. This includes duplicate roots and aliases.

[NextLoan](../theories/Iris/NextLoan.v) lifts this two-call pattern
to arbitrary service bindings with independent loans.
[Iris.CachePair](../theories/Iris/CachePair.v) instantiates it on a
single counted graph, preserving the pinned mapping and the key
through both calls and the final release.
[Linked](../examples/import_cache/Linked.v) compares that execution
with the generated C client under the same callback program. The
proof relates two runs with independent owner multisets. Closing
the graph result restores its initial ordinary owners while the C
client retains the hit. Neither run treats a pending error as an
ordinary return occurrence.

### Reentry during confirmation and release

[CachePairScene](../theories/Runtime/CachePairScene.v) reuses the
insertion fixture. A distinct Python key can change the slot on
either of two reads. [CachePairChecks](../theories/Runtime/CachePairChecks.v)
computes eleven complete histories. Two schedules have opposite
results despite observing the same replacement object.

* If the second hash replaces the initial hit, revalidation reports
  a clean miss. The new object remains in the mapping.
* If both hashes accept the replacement and a weak reference callback
  writes Python `None` during the final C release, the client still
  returns the replacement with a strong reference.

A second-read error releases the mapping, then the inner module
reference, trims import frames, and releases the C temporary. All
three releases see the original error. An error during the first
lookup skips revalidation and trimming.

[CachePairExample](../theories/Iris/CachePairExample.v) starts the
implementation with just the mapping and lookup key rooted and
recovers both after closing any result. The
[generated client cases](../examples/import_cache/LinkedCases.v)
also handle a mapping that stores the key as its own value. The
caller retains the key loan plus one new occurrence of the same
identity. The native test checks this count after removing the key
from the mapping and again after dropping the result.

The fixture reserves all identities in its pool and models the
release callback as a state transition. This checks release order,
root balance and the resulting table contents. The native fixture
observes actual weak-reference clearing.

### Moving a strong edge before release

[Runtime.EdgeTransfer](../theories/Runtime/EdgeTransfer.v) and
[Iris.EdgeTransfer](../theories/Iris/EdgeTransfer.v) model one
stored reference moving to a temporary during cleanup. The source
record is updated before user code can run. The update preserves
the last-root test for every identity. When the source was reachable
it also preserves the entire set marked by graph traversal. The
reachability premise matters because a temporary can keep an object
alive even when it came from an unreachable owner.

The rule singles out an occurrence by splitting the list of other
strong edges at the chosen slot. Any duplicate slot remains an owner
after the temporary is released. The rule returns a linear root for
the temporary and the updated record, ready for a separate release
step with its own callback effects.

### A module retained by the error's traceback

The same failed lookup can leave one or two local aliases of the
module in the failing frame. The native test puts an object with a
`__del__` method between the two slots. That finalizer inspects the
weak reference while `traceback.clear_frames` is running.

| Saved module occurrences | At the catch site | During the middle finalizer | After clearing |
| --- | --- | --- | --- |
| One | Live | Gone | Gone |
| Two | Live | Live | Gone |

The observed order is specific to the pinned CPython 3.13.15 path
for a returned frame. In `Objects/frameobject.c`, `frame_clear`
calls `frame_tp_clear`, which applies `Py_CLEAR` to each fast local
in increasing slot order. The tests avoid inspecting `f_locals`,
which could introduce additional owners. Deleting the sole module
local before raising is the control case. Then the final C release
already clears the weak reference.

[TraceRelease](../theories/Runtime/TraceRelease.v) identifies the
actual last release in the composed client's failure trace. The
[Iris release rule](../theories/Iris/TraceRelease.v) expands the
ordinary ledger with the error and observer roots. The module
occurrence consumed by this release is distinct from the strong
path through the exception, traceback and frame. The
[generated proof](../examples/import_cache/Traceback.v) returns
the pending error and a graph in which the weak-reference read
still succeeds. Clearing the frame is a separate update available
after the call.

[CacheTraceback](../theories/Iris/CacheTraceback.v) verifies both
histories against [the graph](../theories/Runtime/CacheTraceback.v).
[WeakFrame](../theories/Iris/WeakFrame.v) takes one slot at a time,
checks the last-root condition on the updated record, and models a
strong weak-reference read and release inside the finalizer.
The example projects the relevant strong edges and uses a passive
weak reference. It assumes immediate retirement of isolated
objects without resurrection. The drain keeps the error rooted
when it passes from the error indicator to the handler. This is
a graph simulation of the release trace under the API contracts.
It leaves CPython's physical frame storage and traversal code as
separate implementation obligations.
