# A dictionary implementation over the object graph

An identity-key fragment now has a second, fully logical implementation
of `PyDict_SetItem` and `PyDict_DelItem`. The same API contract also
accepts [reentrant Python keys and finalizers](dict-update.md).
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
