From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction Sequence SequenceStorage
  SequenceCopies.

(* Successful storage operations on published sequences. Dispatch,
   capacity checks and allocation failure belong to the enclosing slot. *)
Section Products.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Implicit Types (w : sequence_world Id) (header : sequence_header Id)
    (items : list Id) (x y : Id) (family : array_kind) (arg : operand Id).

  Definition stored w family x items :=
    exists header, payloads w !! x = Some (header, Published family items).

  Definition combined w family x arg items :=
    exists left, stored w family x left /\
      match arg with
      | RepeatBy n => items = repeat_items n left
      | ConcatWith y => exists right, stored w family y right /\ items = left ++ right
      end.

  Lemma stored_agree w family x items other :
    stored w family x items -> stored w family x other -> items = other.
  Proof. intros (ha & Ha) (hb & Hb). congruence. Qed.

  Lemma stored_contents w family x items :
    stored w family x items -> contents (storage_arrays effects) family w x = Some items.
  Proof. intros (header & Hrow). by eapply public_contents. Qed.

  Lemma combined_unique w family x arg items other :
    combined w family x arg items -> combined w family x arg other -> items = other.
  Proof.
    intros (a & Ha & Hleft) (b & Hb & Hright).
    destruct (stored_agree _ _ _ _ _ Ha Hb). destruct arg; last congruence.
    destruct Hleft as (c & Hc & ->), Hright as (d & Hd & ->).
    by rewrite (stored_agree _ _ _ _ _ Hc Hd).
  Qed.

  Lemma repeat_live w items n :
    items_live w items -> items_live w (repeat_items n items).
  Proof. intros Hitems y Hy. apply repeat_member in Hy. by apply Hitems, Hy. Qed.

  Lemma append_live w items other :
    items_live w items -> items_live w other -> items_live w (items ++ other).
  Proof. intros Hleft Hright y Hy. apply elem_of_app in Hy as [Hy|Hy]; auto. Qed.

  Lemma combined_live w family x arg items :
    consistent w -> heap_closed (sequence_heap w) ->
    combined w family x arg items -> items_live w items.
  Proof.
    intros Hconsistent Hclosed (left & (header & Hx) & Hitems).
    have Hleft := published_items_live _ _ _ _ _ Hclosed (Hconsistent _ _ _ Hx).
    destruct arg.
    - destruct Hitems as (right & (head & Hy) & ->). apply append_live; first done.
      exact (published_items_live _ _ _ _ _ Hclosed (Hconsistent _ _ _ Hy)).
    - subst items. by apply repeat_live.
  Qed.

  Lemma put_again w x header h2 phase p2 :
    put_payload (put_payload w x header phase) x h2 p2 = put_payload w x h2 p2.
  Proof. by rewrite /put_payload /= !insert_insert_eq. Qed.

  Definition copied w family y items :=
    put_payload w y (fresh_header effects family) (Published family items).

  Definition copy_product family x arg w y after :=
    exists items, combined w family x arg items /\
      sequence_heap w !! y = None /\ is_class (sequence_heap w) (family_class effects family) /\
      after = copied w family y items.

  Lemma copied_values w family y items :
    stored (copied w family y items) family y items.
  Proof. exists (fresh_header effects family). by rewrite /= lookup_insert_eq. Qed.

  Lemma copy_result family x arg w y after :
    copy_product family x arg w y after ->
    exists items, combined w family x arg items /\ stored after family y items.
  Proof. intros (items & Hin & _ & _ & ->). exists items. split; [done|apply copied_values]. Qed.

  Lemma copy_preserves_inputs w family x arg y after :
    consistent w -> copy_product family x arg w y after ->
    y ≠ x /\ (match arg with ConcatWith z => y ≠ z | RepeatBy _ => True end) /\
    forall k z old, stored w k z old -> stored after k z old.
  Proof.
    intros Hconsistent (items & (left & (header & Hx) & Harg) & Hfresh & _ & ->).
    have Hdistinct : forall z h k values,
      payloads w !! z = Some (h, Published k values) -> y ≠ z.
    { intros z h k values Hz ->. have Hobj := Hconsistent _ _ _ Hz.
      rewrite /object_at Hfresh in Hobj. discriminate. }
    split; first by eapply Hdistinct; eassumption. split.
    - destruct arg; last done. destruct Harg as (right & (h & Hz) & _).
      by eapply Hdistinct; eassumption.
    - intros k z old (h & Hz). exists h.
      by rewrite /= lookup_insert_ne; [eapply Hdistinct; eassumption|done].
  Qed.

  (* Retaining an exact tuple is permitted only when it already has the
     required contents. The dispatcher can use a canonical empty tuple. *)
  Definition reuse_tuple x arg w y :=
    exists items, combined w TuplePayload x arg items /\ stored w TuplePayload y items.

  Lemma repeat_once_tuple w x items :
    stored w TuplePayload x items -> reuse_tuple x (RepeatBy 1) w x.
  Proof.
    intros Hx. exists items. split; last done. exists items. split; first done.
    by rewrite /repeat_items /= app_nil_r.
  Qed.

  Lemma concat_empty_tuple w x y items :
    stored w TuplePayload x items -> stored w TuplePayload y [] ->
    reuse_tuple x (ConcatWith y) w x /\ reuse_tuple y (ConcatWith x) w x.
  Proof.
    intros Hx Hy. split; exists items; split; try done.
    - exists items. split; first done. exists []. by rewrite app_nil_r.
    - exists []. split; first done. by exists items.
  Qed.

  Inductive drain_items : list Id -> sequence_world Id -> sequence_world Id -> Prop :=
  | Drained w : drain_items [] w w
  | Dropped x rest w mid after :
      on_item_release effects x w mid -> drain_items rest mid after ->
      drain_items (x :: rest) w after.

  (* List repetition by a nonpositive count publishes the empty list
     before any drops. Reentrant cleanup need not leave it empty. *)
  Definition inplace_product x arg w after :=
    exists header before items,
      payloads w !! x = Some (header, Published ListPayload before) /\
      combined w ListPayload x arg items /\
      let mid := put_payload w x header (Published ListPayload items) in
      match arg with
      | RepeatBy n => if (n <=? 0)%Z then drain_items (rev before) mid after else after = mid
      | ConcatWith _ => after = mid
      end.

  Lemma inplace_clear x n w header items after :
    (n <= 0)%Z -> payloads w !! x = Some (header, Published ListPayload items) ->
    inplace_product x (RepeatBy n) w after <->
    drain_items (rev items) (put_payload w x header (Published ListPayload [])) after.
  Proof.
    intros Hn Hx. rewrite /inplace_product (proj2 (Z.leb_le _ _) Hn). split.
    - intros (h & previous & result & Hrow & (left & (h' & Hin) & ->) & Hdrop).
      rewrite Hx in Hrow, Hin. injection Hrow as <- <-. injection Hin as <- <-.
      by rewrite negative_repeat in Hdrop.
    - intros Hdrop. exists header, items, []. split; first done. split; last done.
      exists items. split; first by exists header. by rewrite negative_repeat.
  Qed.

  Lemma inplace_visible x arg w items after :
    (match arg with RepeatBy n => (0 < n)%Z | ConcatWith _ => True end) ->
    combined w ListPayload x arg items -> inplace_product x arg w after ->
    stored after ListPayload x items.
  Proof.
    intros Hkeep Hcombined (header & old & result & _ & Hresult & Hafter).
    rewrite (combined_unique _ _ _ _ _ _ Hcombined Hresult).
    destruct arg; simpl in Hafter.
    - subst after. exists header. by rewrite /= lookup_insert_eq.
    - rewrite (proj2 (Z.leb_gt _ _) Hkeep) in Hafter. subst after.
      exists header. by rewrite /= lookup_insert_eq.
  Qed.
End Products.
