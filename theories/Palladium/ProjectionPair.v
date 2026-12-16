From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Tracing Result.
From SnakeEyes.Palladium Require Import Language Sequences ProjectionRoots ProjectionCaller
  ProjectionRuns.

(* Two projections from one published receiver. Call one has to
   succeed to pass its item on. Call two may raise. Each call leaves
   the world unchanged. A collection boundary can follow call two. *)
Section Pair.
  Context `{Countable Id}.
  Variable outside : gmultiset Id.
  Variable limit : Z.
  Variable fault x : Id.
  Variable items : list Id.
  Variable i j : Z.
  Variable w : sequence_state Id.
  Implicit Types (y : Id) (r : api_result Id Id).

  Definition pair_boundary y r :=
    projection_boundary (outside ⊎ {[+ y +]}) fault w r.

  Definition projection_pair y r :=
    projection_behavior limit fault x items i w (outside ⊎ {[+ x +]}) (Returned y) ∧
    projection_behavior limit fault x items j w (outside ⊎ {[+ y +]}) r ∧
    live (objects (pair_boundary y r)) y ∧
    live (objects (pair_boundary y r)) (output_identity r).

  Variable header : sequence_header Id.
  Variable family : array_kind.
  Hypothesis Hclosed : heap_closed (objects w).
  Hypothesis Hvalid : consistent (storage w).
  Hypothesis Hrow : payloads (storage w) !! x = Some (header,Published family items).
  Hypothesis Hroots : rooted (objects w) outside.
  Hypothesis Hfault : live (objects w) fault.

  Local Lemma owner y :
    live (objects w) y -> rooted (objects w) (outside ⊎ {[+ y +]}).
  Proof.
    intros Hy z. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
    intros [Hmember| ->]; first by apply Hroots. done.
  Qed.

  Theorem paired_projections y :
    at_index items i = Some y -> projection_pair y (item_result fault items j).
  Proof.
    intros Hi.
    have Hentry := Hvalid _ _ _ Hrow.
    have Hx : live (objects w) x := ex_intro _ _ Hentry.
    have Hall : items_live (storage w) items.
    { apply full_slots_live. exact (stored_slots_live _ _ _ _ Hclosed Hentry). }
    have Hy := Hall y (index_member _ _ _ Hi).
    have Hfirst := projected_runs limit fault x header family items i w Hrow _
      Hclosed Hvalid (owner _ Hx) Hfault.
    rewrite /item_result Hi in Hfirst. split; first done.
    split; first by apply (projected_runs _ _ _ header family); [done|done|done|by apply owner|done].
    set z := output_identity (item_result fault items j).
    have Hz : live (objects w) z.
    { rewrite /z /item_result. destruct (at_index items j) as [value|] eqn:Hj; last done.
      by apply Hall, (index_member _ _ _ Hj). }
    set rs := projection_roots (outside ⊎ {[+ y +]}) fault z.
    have Hrooted : rooted (objects w) rs.
    { intros v. rewrite /rs /projection_roots !gmultiset_elem_of_disj_union
        !gmultiset_elem_of_singleton.
      intros [[[Ho| ->]| ->]| ->]; first by apply Hroots. all: done. }
    have Hlive := proj1 (proj2 (sweep_valid _ _ Hclosed Hrooted)).
    split; [apply (Hlive y)|apply (Hlive z)]; unfold rs, projection_roots; multiset_solver.
  Qed.
End Pair.
