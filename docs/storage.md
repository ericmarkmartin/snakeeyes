# Sequence and dictionary storage

The storage proofs use the [object graph](iris.md) for identity and
liveness. A logical table describes the contents of each container.
Every initialized slot contributes a strong edge, including both halves
of each dictionary entry. Class links, attributes and unrelated strong
edges survive changes to the payload. The model specifies no machine
addresses, capacities, hash table layout or physical reference counts.

## Lists and tuples

[Runtime/SequenceStorage.v](../theories/Runtime/SequenceStorage.v) supplies
concrete logical models for the existing `Indexed`, `Mutation` and
`Construction` relations. [Iris/SequenceStorage.v](../theories/Iris/SequenceStorage.v)
connects these models to the object store.

A builder owns the container root and exclusive access to private slots.
An unfilled slot has no graph target and prevents the sequence from
exposing complete contents. A slot containing Python `None` is initialized.
`fill_builder` consumes the incoming reference and preserves any displaced
item for cleanup. Once every slot is filled, `ready_view` proves the
contents without changing the world. `publish_builder` changes the logical
phase and preserves the graph. The sequence rules allow changes to
published lists and keep published tuples immutable.

A structural borrow holds a fraction of the sequence fact. Returning it
restores the writer's share. Promoting it first gives the selected item
an independent root. The `reverse_during_release` example follows a list
through three states.

| Moment | Contents |
| --- | --- |
| Before replacement | `[old, next]` |
| On entry to the release callback | `[value, next]` |
| After that callback reverses the list | `[next, value]` |

The caller still owns `old` at the end. In the more general
`retain_across_replacement` theorem the callback supplies its own
postcondition, so the proof does not assume that the committed list
survives a reentrant call unchanged.

## Dictionaries

[Runtime/DictStorage.v](../theories/Runtime/DictStorage.v) adds a disjoint
dictionary table to the sequence world. Both tables share a single
authoritative object graph and root multiset. `sequence_update_frame` in
[Iris/DictStorage.v](../theories/Iris/DictStorage.v) lets a sequence update
preserve the dictionary table.

The table stores ordered optional cells. `DictWalk.dict_next` skips holes.
Under stable equality, replacing an entry keeps the resident key's identity
and position, and deletion leaves a hole. `replay_projection` proves that
replaying updates on sparse cells has the same live entries as
`DictMerge.replay_one`. Hashing or comparison that changes the dictionary
requires the general callback relations and a fresh snapshot.

`Sparse.promote_aliases_then_delete` builds an example from an empty
store. A cursor skips a hole and reads the same object as key and value.
The proof promotes both references, returns the structural borrow and
deletes the entry using a distinct but equal search key. After releasing
the dictionary's two displaced references, the caller still has two
independent roots for the live object.

Clearing a dictionary also separates the update from cleanup.
`detach_dictionary` roots every key and value before removing all cells.
`clear_with_release` gives those roots and the empty dictionary to the
release callback, which can insert entries again.
