# A dictionary implementation over the object graph

The identity-key fragment implements dictionary reads and writes in
Iris over the authoritative object graph. The same API contracts accept
[reentrant Python keys and finalizers](dict-update.md).
The implementation here has a deliberately small domain.

* Keys have stable identity equality and share one valid hash. Every
  distinct key collides with every other key.
* A distinguished combined dictionary stores unique resident identities.
  It can contain holes and share arbitrary live objects with the rest of
  the graph. Each assignment succeeds without allocation failure.
* Dropping a root defers collection. No watcher, equality method, hash
  override or finalizer runs in this implementation.
* Deleting a missing key sets a reserved exception instance. Its class
  and payload are opaque. The indicator and its independent strong root
  are both tracked.

## Lookup and storage

`Runtime/IdentityTable.v` instantiates the shared probe semantics with a
linear walk from bucket zero, over the same cells used by `PyDict_Next`.
The final bucket is empty. `scan_at` proves by induction that probing any
suffix returns exactly the direct search result, including after arbitrary
holes. This gives a total lookup implementation without a retry limit.
The CPython policies for ordinary dictionaries and sets remain separate.

`Runtime/DictStorageUpdate.v` supplies the mutation model. `write_exact`
determines the result and world for each write. A replacement updates the
same position. A deletion leaves a hole. A new insertion appends in
insertion order. `result_valid` and `result_read` prove that the resulting
dictionary is valid and a later read has the intended result.

`Iris/DictionaryState.v` combines the sequence and dictionary authorities,
the graph indicator, and the reserved root. It retains independent
references to both inputs before hashing. `Iris/DictStorageRead.v` reads
the current authoritative table. `Iris/DictExchange.v` transfers root
occurrences to and from the object graph on publication and detachment.
The proof covers identical keys and values, an old value identical to the
replacement, and a value that is the dictionary itself.

`Iris/DictStorageUpdate.v` proves the generic set and delete contracts.
`Iris/DictRealization.v` proves that each logical binding can be run as
an Iris update, yielding a result and its postcondition.
`Iris/DictExample.v` allocates a dictionary and stores one object as both
key and value. Replacing the value with the dictionary creates a cycle.
The proof removes it, deletes again, observes the pending exception and
clears the indicator. Four caller roots survive and one hole remains.

## Borrowed and owned reads

`Runtime/DictStorageLookup.v` proves that the same table search underlies
`PyDict_Contains`, `PyDict_GetItem`, `PyDict_GetItemWithError`, and
`PyDict_GetItemRef`. The two borrowed getters agree here because the
identity probe cannot raise. [Reentrant probes](hash-probes.md) treat
reporting and clearing an exception as separate effects.

`Iris/DictStorageLookup.v` derives liveness of a borrowed value from the
dictionary edges and the closed object heap. A borrow gives the client
no additional root. `Iris/DictStorageReference.v` obtains an independent
root on a strong hit before publishing the status and optional handle.
A miss returns status zero and no handle. The implementation of
`Py_XNewRef` uses the same root operation on a still valid borrow.
`Iris/DictLookupRealization.v` and `Iris/RealizePublication.v` prove that
these operations yield their promised results as Iris updates.

The [take client](dict-take.md) performs a strong lookup and deletes the
key on a hit. `Iris/DictStorageTake.v` proves that the returned root
outlives that deletion. Its `install_promote_take` example first sets an
entry, promotes a borrow, takes the same entry, and takes the missing key
again. The caller retains the original value and two independently owned
results. The key is absent and the exception indicator is clear.

`examples/dictionary/Storage.v` and `examples/mutation/Membership.v`
specialize the generated Caesium client proofs to this model. The native
dictionary regression combines promotion and extraction behind a hole,
including a value identical to the key and a dictionary containing itself.
The regression checks both aliases in CPython's reference counts.
The logical implementation and C client proofs use the same relations.
A concrete C implementation would additionally need to justify its ABI
representation and prove its entry points implement the contracts.

## A client that sets then deletes

`client_dict_put_remove` returns early on a failed set and otherwise
returns the status of deleting the same key. `Iris/WriteThenDelete.v`
composes both calls without assuming deletion succeeds.
`examples/mutation/Proof.v` verifies the generated C control flow, and
`examples/mutation/Storage.v` specializes the client to the identity table.
Here both calls succeed and the key is absent on return. The native
regression also shows why the general contract needs its weaker guarantee.
A displaced value's finalizer clears the dictionary between calls,
so deletion raises `KeyError`.

The graph realizes the logical contracts. The C client proofs assume a
Caesium implementation of those contracts at the ABI boundary. Relating a
particular C or Rust runtime to the graph requires a separate refinement
and interoperability argument.
