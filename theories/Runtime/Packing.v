From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Construction
  SequenceStorage BuilderProfile TuplePack.

Section Tuples.
  Context `{Countable Id, !Infinite Id}.
  Variable policy : builder_profile Id.
  Local Notation family := TuplePayload.
  Local Notation fx := (builder_effects policy).
  Local Notation header := (fresh_header fx family).
  Local Notation fresh := fresh_sequence.
  Implicit Types (items : list Id) (w : sequence_world Id).

  Definition slots items w := new_slots policy family (Z.of_nat (length items)) w.
  Definition filled items w :=
    put_payload (slots items w) (fresh w) header (PrivateSlots family (Some <$> items)).
  Definition assembled items w :=
    put_payload (filled items w) (fresh w) header (Published family items).

  Lemma retained items w :
    items_live w items -> items_live (slots items w) items.
  Proof.
    intros Hitems y Hy. destruct (Hitems y Hy) as [d Hd]. exists d.
    unfold object_at in *. rewrite /slots /new_slots /put_payload /= lookup_insert_ne; last done.
    intros Heq. subst y. by rewrite fresh_sequence_absent in Hd.
  Qed.

  Lemma private_ready items w :
    payloads (filled items w) !! fresh w =
    Some (header,PrivateSlots family (Some <$> items)).
  Proof. by rewrite /filled /put_payload /= lookup_insert_eq. Qed.

  Lemma public_ready items w :
    payloads (assembled items w) !! fresh w = Some (header,Published family items).
  Proof. by rewrite /assembled /put_payload /= lookup_insert_eq. Qed.

  Lemma install_batch items w :
    items_live w items ->
    install (builder_model policy) family (fresh w) (Some <$> items)
      (slots items w) (filled items w).
  Proof.
    intros Hitems. exists header,(vacant (Z.of_nat (length items))).
    split; first by rewrite /slots /new_slots /put_payload /= lookup_insert_eq.
    split; first by rewrite length_fmap /vacant repeat_length Nat2Z.id.
    split; last done. by apply full_slots_live, retained.
  Qed.

  Variable empty : Id.
  Local Notation model := (storage_packing fx empty).
  Local Notation fault := (build_fault policy AllocationFailed).
  Definition over_budget items :=
    bool_decide (payload_limit policy family < Z.of_nat (length items))%Z.

  (* The singleton is reused even if the budget forbids a new tuple. *)
  Definition predict items w : api_result Id Id * sequence_world Id :=
    match items with
    | [] => (Returned empty,w)
    | _ :: _ =>
        if over_budget items then (Raised fault,w)
        else (Returned (fresh w), assembled items w)
    end.
  Definition packing items : effect (sequence_world Id) Id Id :=
    λ w out after, out = (predict items w).1 ∧ after = (predict items w).2.

  Lemma exact_packing items w :
    effect_at (packing items) w (predict items w).1 (predict items w).2.
  Proof. done. Qed.

  Lemma packed_size items :
    size_failure policy family (Z.of_nat (length items)) =
      if over_budget items then Some AllocationFailed else None.
  Proof.
    rewrite /size_failure /over_budget.
    have Hn : (Z.of_nat (length items) <? 0)%Z = false by apply Z.ltb_ge, Nat2Z.is_nonneg.
    rewrite Hn.
    destruct (Z.ltb_spec (payload_limit policy family) (Z.of_nat (length items)));
      case_bool_decide; first [done|lia].
  Qed.

  Lemma success items w :
    items ≠ [] -> over_budget items = false -> items_live w items ->
    is_class (sequence_heap w) (payload_class policy family) ->
    pack model items w (Returned (fresh w)) (assembled items w).
  Proof.
    intros Hne Hsize Hlive Hclass.
    have Hok : size_failure policy family (Z.of_nat (length items)) = None.
    { by rewrite packed_size Hsize. }
    destruct items as [|y ys]; first done. exists (filled (y :: ys) w). split.
    - exists (slots (y :: ys) w). split; first by apply new_slots_created.
      split; first by apply install_batch. eapply ready_contents. apply private_ready.
    - split; last by eapply public_contents; apply public_ready.
      exists header,(y :: ys). split; [apply private_ready|done].
  Qed.

  Theorem refines items w out after :
    contents (arrays (builder_model policy)) family w empty = Some [] ->
    is_class (sequence_heap w) (payload_class policy family) -> items_live w items ->
    packing items w out after -> pack model items w out after.
  Proof.
    intros Hem Hclass Hlive [-> ->]. destruct items as [|y ys]; first done.
    unfold predict. destruct (over_budget (y :: ys)) eqn:Hsize;
      last by apply success.
    exists w. split; last done. exists w. split; last done.
    apply NoSpace; [apply Nat2Z.is_nonneg|done].
  Qed.
End Tuples.
