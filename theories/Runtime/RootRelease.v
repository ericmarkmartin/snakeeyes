From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset.
From SnakeEyes.Runtime Require Import Objects Collection Tracing.

(* A sweep followed solely by releasing roots and sweeping again.
   Callbacks that edit records require new reachability proofs in the
   changed heap. Multiplicities need not agree between the two sweeps. *)
Section Release.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable first last : gmultiset Id.
  Hypothesis closed : heap_closed h.
  Hypothesis roots : rooted h first.
  Hypothesis kept : ∀ x,x ∈ last -> x ∈ first.
  Local Notation mid := (sweep h first).
  Local Notation freed := (candidates mid last).
  Local Notation earlier := (candidates h first).

  Lemma still_reaches x : reaches mid last x ↔ reaches h last x.
  Proof.
    destruct (all_unreachable_safe _ _ _ (candidates_exact _ _ closed roots)) as [Ho He].
    symmetry. apply reachability_preserved; last done. intros y Hy. by apply Ho,kept.
  Qed.

  Lemma difference x d :
    freed !! x = Some d ↔ object_at h x d ∧ reaches h first x ∧ ¬ reaches h last x.
  Proof.
    destruct (sweep_valid _ _ closed roots) as [Hclosed [Hroots _]].
    have Hlast : rooted mid last by intros y Hy; apply Hroots,kept.
    rewrite (candidates_exact _ _ Hclosed Hlast x d) sweep_record
      (mark_exact _ _ closed roots).
    rewrite -(still_reaches x) /reaches. tauto.
  Qed.

  Lemma disjoint : freed ##ₘ earlier.
  Proof.
    apply map_disjoint_spec. intros x d e Hnew Hold.
    apply difference in Hnew as [_ [Hy _]].
    by apply (candidates_exact _ _ closed roots) in Hold as [_ Hbad].
  Qed.

  Theorem partition : candidates h last = freed ∪ earlier.
  Proof.
    have Hlast : rooted h last by intros y Hy; apply roots,kept.
    apply map_eq. intros x. apply option_eq. intros d.
    rewrite (lookup_union_Some _ _ _ _ disjoint) difference
      (candidates_exact _ _ closed Hlast x d) (candidates_exact _ _ closed roots x d).
    have Hsub : reaches h last x -> reaches h first x by apply reaches_more_roots.
    destruct (decide (x ∈ mark h first)) as [Hy|Hy].
    - apply (mark_exact _ _ closed roots) in Hy. unfold reaches in *. tauto.
    - have Hno : ¬ reaches h first x by intros Hy'; apply Hy,(mark_exact _ _ closed roots).
      unfold reaches in *. tauto.
  Qed.

  Theorem compose : sweep mid last = sweep h last.
  Proof.
    change (retire_group mid freed = retire_group h (candidates h last)).
    rewrite partition /retire_group /tombstones map_fmap_union.
    by rewrite /sweep /retire_group /tombstones assoc_L.
  Qed.

  (* Losing one occurrence cannot uncover a component if another
     root still reaches it, possibly through an indirect edge. *)
  Lemma no_losses :
    (∀ x,x ∈ first -> reaches h last x) -> freed = ∅.
  Proof.
    intros Hcover. apply map_empty. intros x. destruct (freed !! x) as [d|] eqn:Hd; last done.
    apply difference in Hd as [_ [Ha Hb]]. exfalso. apply Hb. clear Hb.
    induction Ha as [y Hy|y d' z _ IH Hrecord Hedge]; first by apply Hcover.
    eapply ReachEdge; eassumption.
  Qed.
End Release.
