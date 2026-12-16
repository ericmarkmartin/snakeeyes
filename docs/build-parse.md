# Building and parsing on one object graph

The [generated C client](../examples/parse_args/parse_args.c)
`client_build_and_hold` calls `Py_BuildValue` with one object, passes the
result to `client_hold` and then drops the temporary. The nested client
uses `PyArg_ParseTuple` to borrow the first item and `Py_XNewRef` to
promote it. Both calls carry the actual format bytes. The required
parser shape is one object unit, including its permitted diagnostic
suffixes.

For an input tuple `(x,)` the parentheses in the build format determine
which object the C client returns.

| Build format | Temporary | Returned object | Original input root |
| --- | --- | --- | --- |
| `O` or `S` | The input tuple | `x` | Retained |
| `N` | The input tuple | `x` | Consumed |
| `(O)` or `(S)` | A singleton containing the input tuple | The input tuple | Retained |
| `(N)` | A singleton containing the input tuple | The input tuple | Consumed |

The last row gives the caller a new root for an identity whose original
root was consumed. When the build fails the caller gets no new root.
The construction exception remains pending and the parser is skipped.
A successful build always incurs one drop, including when parsing fails.
In the ungrouped case a non-tuple triggers the system error and a wrong
number of tuple items triggers the type error.

## Proof structure

[The runtime composition](../theories/Runtime/BuildParse.v) combines
the [builder](build-objects.md) and [parser](graph-arguments.md) using
`chain` and `cleanup`. `read_only_at` lifts a read over the heap to
the whole sequence state. `roundtrip_exact` determines every result and
state of this composition. `installed` connects a newly published tuple
to the parser's direct graph lookup. `automatic` and `grouped` give the
one-object cases above.

[The Iris state](../theories/Iris/BuildParse.v) shares an authoritative
graph, an exception indicator and a system error reserve between the
two operations. The parser uses the type error reserve while the builder's
sequence metadata, cache and other roots are framed out. The proof
restores them before releasing the temporary, even if an exception is
pending.

[The builder link](../theories/CAPI/TestedBuild.v) asks the foreign
implementation for permission to branch on a non-null result.
`as_builds` recovers the ordinary builder link. `wp_build_and_hold`
in [Roundtrip.v](../examples/parse_args/Roundtrip.v) verifies both
generated bodies using the graph links for building, parsing,
promotion and release. It restores each format permission with its
original fraction, returns the exact pointer and accounts for the
pending exception, the input root and the new result root.

The graph uses a deterministic allocation budget and defers collection.
Dropping the temporary removes a root. Running a finalizer during that
drop, and proving the foreign links from concrete CPython bodies, remain
outside this result.

[Native tests](../examples/parse_args/check_parse_args.py) use a tuple
subclass whose Python methods raise, check reference counts and observe
the retained item with a weak reference. A [test adapter](../examples/parse_args/inspect.c)
supplies an independent reference for every `N` call.

## Executing the graph model

[BuildParseRun](../theories/Iris/BuildParseRun.v) proves a
language-independent execution rule for any supported list of object
arguments and either parser shape. The builder consumes each transfer
and restores the loan list. The parser has an exclusive local slot,
and on success its output obtains a separate root. This rule realizes
both operations as Iris updates, so no external function table or C
pointer assumptions are needed.

[RoundtripRun](../examples/parse_args/RoundtripRun.v) starts from a
fresh interpreter graph with a two-item allocation limit. Three runs
exercise the branches.

* Building `()` then parsing `|O` returns an independently rooted copy
  of the cached tuple's handle. The cache still holds its own root.
* Building `OON` with a repeated loan fails the size check. It
  consumes the transfer, returns the one loan and leaves the optional
  parser's old slot untouched.
* Building `(S)` then parsing `O` yields two references to one
  identity. A second build with `NN` consumes both and stores two
  edges to it. The next required parse rejects the pair. Its old
  output word survives without conferring permission to use the item.

## Retiring the fresh tuple

[GroupLifetime](../theories/Runtime/GroupLifetime.v) also defines an
eager cleanup policy for an explicit, nonempty tuple group. A failed
allocation leaves both the graph and the local unchanged. A successful
one publishes the tuple, runs the parser and retires the fresh tuple
on either parser exit. `retire_exact` restores the entire original
payload map and records one tombstone in the graph. The allocator
cannot reuse that identity. This policy applies only to the temporary
container. Child objects still use deferred collection.

[GroupState](../theories/Iris/GroupState.v) exposes the precise root
multiset behind the shared state. [GroupBuilder](../theories/Iris/GroupBuilder.v)
keeps the publication resource through the call to the parser.
[The cleanup proof](../theories/Iris/GroupLifetime.v) combines the
original graph's closure, freshness and exact multiplicities to prove
that no root or incoming edge remains when the tuple is retired.
The final base multiset subtracts each transfer and adds one root
for a successful promotion. The indicator keeps its own separate
root on failure. Empty groups still use the cached object and the
previous execution rule.

[The worked examples](../examples/parse_args/Groups.v) include two
successive transfers of the same object into fresh tuples. Both
promotions preserve the input root count and both temporary identities
are retired. Another run builds a pair, whose arity the optional
parser rejects. Its local still names the retired temporary. The
failed-allocation example transfers a reference to
the reserved error itself and proves that the new indicator root
survives the transfer.

### Eager cleanup in the C client

[GroupEntry](../theories/Iris/GroupEntry.v) provides a builder binding
for nonempty explicit groups. Its realization proves that the graph
can deliver the promised publication resource, exact root count and
exception state. [GroupLink](../theories/CAPI/GroupLink.v) connects
this worker to the format decoder and checked pointer table. The
release link consumes the temporary root and its full publication
share in sequence.

[The eager client proof](../examples/parse_args/Eager.v) uses those
links and the [counted parser](../examples/parse_args/Counted.v).
`wp_eager` verifies the same `client_build_and_hold` body under the
fresh-group policy. On allocation failure it preserves the original
world, consumes any transfer and returns null. On success it returns
a checked pointer to the promoted object and proves the temporary is
retired. The foreign links are obligations on the chosen implementation.
The graph worker and release are realizable independently of the C
calling convention.

### Two inputs with the same address

[PairFailure](../examples/parse_args/PairFailure.v) verifies
`client_build_pair_and_hold`. It passes one pointer twice to the
variadic builder, then calls the optional single-argument parser and
drops the tuple before returning. The builder can fail first. If
it succeeds, the parser always rejects the pair. Both branches
return null and leave the corresponding exception pending.

The ownership statement distinguishes all four patterns. One loan
covers both retained reads in `(OO)`. The mixed patterns need both
a loan and a separate root. In `(NN)` both words require their own
root and there is no loan. Given a base multiset plus precisely the
transfers, the client restores the base exactly, including arbitrary
other occurrences of the same identity. Only a successful allocation
creates a new retired identity.

The [native regression](../examples/parse_args/check_parse_args.py)
checks the four patterns using an externally owned item. A second
test gives both references to the builder, checks that the parser's
named diagnostic survives cleanup and observes the child disappearing
through a weak reference. Immediate child deallocation is a CPython
observation. This graph profile only retires the tuple immediately.

The [guarded call rule](../theories/CAPI/PositionCount.v) requires
the promotion implementation only for a successful selection.
`wp_pair_guarded` therefore needs no proof about `Py_XNewRef` for
any two-word pattern. If the allocation budget rejects two words,
the caller also needs no proof of the parser, nested wrapper or
release. The builder must still account for every transfer. The
original unconditional forms follow by supplying all services.
