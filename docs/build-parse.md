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
