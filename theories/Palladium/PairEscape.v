From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Tracing.
From SnakeEyes.Palladium Require Import Language Sequences Examples TupleExamples TupleEscape
  ProjectionRoots ProjectionPair.

(* The first caller keeps an item while the second projects from the
   same tuple. The chosen sweep follows both calls, so the original
   tuple has no remaining roots. *)
Definition projected_twice limit i j y r :=
  projection_pair ∅ limit 5 3 tuple_items i j tuple_state y r.

Lemma run_tuple_pair limit i j y :
  at_index tuple_items i = Some y ->
  projected_twice limit i j y (item_result 5 tuple_items j).
Proof.
  intros Hy. destruct tuple_valid as (Hclosed & Hvalid & Hlive).
  exact (paired_projections ∅ limit 5 3 tuple_items i j tuple_state receiver_header TuplePayload
    Hclosed Hvalid eq_refl escape_empty Hlive y Hy).
Qed.

Definition pair_graph y r := pair_boundary ∅ 5 tuple_state y r.

Example two_owned_members limit :
  projected_twice limit 0%Z 1%Z 4 (Returned 4) ∧
  multiplicity 4 (projection_roots (∅ ⊎ {[+ 4 +]}) 5 4) = 2 ∧
  objects (pair_graph 4 (Returned 4)) !! 3 = Some None ∧
  object_at (objects (pair_graph 4 (Returned 4))) 4 (ObjectRecord 0 Ordinary ∅ []).
Proof.
  split; first by apply run_tuple_pair. vm_compute. by repeat split.
Qed.

Example second_failure_preserves_first limit :
  projected_twice limit 0%Z 4%Z 4 (Raised 5) ∧
  objects (pair_graph 4 (Raised 5)) !! 3 = Some None ∧
  object_at (objects (pair_graph 4 (Raised 5))) 4 (ObjectRecord 0 Ordinary ∅ []) ∧
  object_at (objects (pair_graph 4 (Raised 5))) 5 (ObjectRecord 0 Ordinary ∅ []).
Proof.
  split; first by apply run_tuple_pair. vm_compute. by repeat split.
Qed.

(* The first result, second error and runtime reserve are three
   occurrences of the very same object. *)
Example three_roles_one_identity limit :
  projected_twice limit 3%Z 4%Z 5 (Raised 5) ∧
  multiplicity 5 (projection_roots (∅ ⊎ {[+ 5 +]}) 5 5) = 3 ∧
  objects (pair_graph 5 (Raised 5)) !! 4 = Some None.
Proof. split; first by apply run_tuple_pair. vm_compute. by split. Qed.
