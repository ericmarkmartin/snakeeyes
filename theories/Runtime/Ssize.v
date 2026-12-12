From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

(* Signed Py_ssize_t on a two's-complement target with this maximum. *)
Record py_ssize_t (ssize_max : Z) := {
  ssize_value : Z;
  ssize_range : -(ssize_max + 1) <= ssize_value <= ssize_max
}.

Arguments ssize_value {ssize_max} _.
Arguments ssize_range {ssize_max} _.
