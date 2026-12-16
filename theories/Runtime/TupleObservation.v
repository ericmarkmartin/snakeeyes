From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Construction
  SequenceStorage SequenceProducts OccupiedTuple.

Section Observation.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Local Notation arrays := (storage_arrays effects).
  Local Notation build := (storage_construction effects).
  Local Notation hdr := (fresh_header effects TuplePayload).
  Local Notation stage := (complete effects).
  Implicit Types (w after : sequence_world Id) (x old y : Id).

  Definition one_hole w x := put_payload w x hdr (PrivateSlots TuplePayload [None]).

  Lemma install_first w x old :
    live (sequence_heap w) old ->
    fill build TuplePayload x [None] 0 old (one_hole w x) [Some old]
      (Returned tt) (stage w x [old]).
  Proof.
    intros Hlive.
    have Hrow : payloads (one_hole w x) !! x = Some (hdr, PrivateSlots TuplePayload [None])
      by rewrite /one_hole /put_payload /= lookup_insert_eq.
    have Hslots : slots_live (one_hole w x) (replace_at [None] 0 (Some old)).
    { apply updated_slots_live.
      - intros y Hy. rewrite elem_of_cons elem_of_nil in Hy. naive_solver.
      - by apply live_insert. }
    have Hfill := initialized_slot effects _ _ _ _ _ 0 old Hrow eq_refl Hslots.
    by rewrite /one_hole put_again in Hfill.
  Qed.

  (* Release can change the final state. The read belongs to the
     intermediate world in which the new pointer is already visible. *)
  Definition observed_replacement w x old y after :=
    let installed := stage w x [old] in
    let mid := stage w x [y] in
    fill build TuplePayload x [None] 0 old (one_hole w x) [Some old] (Returned tt) installed ∧
    fill build TuplePayload x [Some old] 0 y installed [Some y] (Returned tt) after ∧
    contents arrays TuplePayload mid x = Some [y] ∧
    effect_at (λ u, array_read arrays [y] u 0) mid (Returned y) mid ∧
    on_item_release effects old mid after.

  Lemma observe_second_fill w x old y after :
    live (sequence_heap w) old ->
    fill build TuplePayload x [Some old] 0 y (stage w x [old]) [Some y] (Returned tt) after ->
    observed_replacement w x old y after.
  Proof.
    intros Hlive Hfill. split; first by apply install_first. split; first done.
    destruct (installed effects w x [old] 0 old y eq_refl) as [Hread Hexact].
    split; first done. split; first done.
    by destruct (displacement effects w x [old] 0 old y _ _ _ eq_refl Hfill) as (_ & _ & _ & _ & Hrelease).
  Qed.
End Observation.
