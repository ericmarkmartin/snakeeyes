From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage TupleView.
Local Open Scope Z_scope.

(* A finite payload budget, a supply of fresh identities, deferred
   collection, and one reserved exception per failure reason. A runtime
   may choose other policies while keeping the construction contracts. *)
Record builder_profile (Id : Type) := BuilderProfile {
  payload_class : array_kind -> Id;
  payload_limit : array_kind -> Z;
  build_fault : build_failure -> Id;
  array_fault : index_error -> Id
}.
Arguments BuilderProfile {Id} _ _ _ _.
Arguments payload_class {Id} _.
Arguments payload_limit {Id} _.
Arguments build_fault {Id} _.
Arguments array_fault {Id} _.

Section Profile.
  Context `{Countable Id}.
  Variable policy : builder_profile Id.
  Implicit Types (w : sequence_world Id) (family : array_kind) (x y : Id).

  Definition builder_effects : sequence_effects Id Id :=
    {| family_class := payload_class policy;
       on_index_error := λ why w e after, e = array_fault policy why ∧ after = w;
       on_build_error := λ why w e after, e = build_fault policy why ∧ after = w;
       on_item_release := λ _ w after, after = w;
       tuple_is_shared := λ w x, ∃ header xs,
         payloads w !! x = Some (header, Published TuplePayload xs) |}.

  Definition builder_model := storage_construction builder_effects.

  Definition size_failure family n :=
    if n <? 0 then Some NegativeSize
    else if payload_limit policy family <? n then Some AllocationFailed
    else None.

  Lemma size_accepted family n :
    size_failure family n = None <-> 0 <= n <= payload_limit policy family.
  Proof.
    rewrite /size_failure. destruct (n <? 0) eqn:Hn.
    - apply Z.ltb_lt in Hn. split; [discriminate|lia].
    - apply Z.ltb_ge in Hn. destruct (payload_limit policy family <? n) eqn:Hlimit.
      + apply Z.ltb_lt in Hlimit. split; [discriminate|lia].
      + apply Z.ltb_ge in Hlimit. split; [lia|done].
  Qed.

  Lemma size_rejected family n why w :
    size_failure family n = Some why ->
    create builder_model family n w (Raised (build_fault policy why)) w.
  Proof.
    rewrite /size_failure. destruct (n <? 0) eqn:Hn.
    - intros [= <-]. apply BadSize; [by apply Z.ltb_lt|done].
    - destruct (payload_limit policy family <? n); last discriminate.
      intros [= <-]. apply NoSpace; [by apply Z.ltb_ge|done].
  Qed.

  Lemma slot_rejected family x slots n y w :
    at_index slots n = None ->
    fill builder_model family x slots n y w slots (Raised (build_fault policy InvalidSlot)) w.
  Proof.
    intros Hslot. eapply Refused with (why := InvalidSlot); [done|by left|]. by exists w.
  Qed.

  Lemma shared_rejected y w :
    reject_item builder_model SharedTuple y w (build_fault policy SharedTuple) w.
  Proof. by exists w. Qed.

  Lemma old_dropped old w : drop_previous builder_model old w w.
  Proof. by destruct old. Qed.

  Lemma ready_tuple_graph w x xs :
    consistent w -> contents (arrays builder_model) TuplePayload w x = Some xs ->
    read_tuple (sequence_heap w) x = Some xs.
  Proof.
    intros Hconsistent. simpl. rewrite /storage_contents.
    destruct (payloads w !! x) as [[header phase]|] eqn:Hx; last discriminate.
    have Hd := Hconsistent _ _ _ Hx.
    destruct (phase_kind phase) eqn:Hkind; first discriminate. intros Hready.
    rewrite /read_tuple Hd /sequence_record Hkind Hready. done.
  Qed.

  Context `{!Infinite Id}.

  (* Tombstones remain in the domain. A retired identity cannot be
     selected by this allocator, even after the last root is dropped. *)
  Definition fresh_sequence w := fresh (dom (sequence_heap w)).
  Definition new_slots family n w :=
    put_payload w (fresh_sequence w) (fresh_header builder_effects family)
      (PrivateSlots family (vacant n)).

  Lemma fresh_sequence_absent w : sequence_heap w !! fresh_sequence w = None.
  Proof. rewrite -not_elem_of_dom /fresh_sequence. apply is_fresh. Qed.

  Lemma new_slots_created family n w :
    size_failure family n = None -> is_class (sequence_heap w) (payload_class policy family) ->
    create builder_model family n w (Returned (fresh_sequence w)) (new_slots family n w).
  Proof.
    intros Hn Hcls. apply Created; first by apply size_accepted in Hn; lia.
    split; first apply fresh_sequence_absent. done.
  Qed.
End Profile.

(* The choice is made from the authoritative table. Rejection still
   carries the incoming identity, since that reference must be dropped. *)
Inductive slot_plan (Id : Type) :=
| StoreSlot (header : sequence_header Id) (slots : list (option Id)) (old : option Id)
    (x : Id) (n : Z) (y : Id)
| RefuseSlot (why : build_failure) (y : Id).
Arguments StoreSlot {Id} _ _ _ _ _ _.
Arguments RefuseSlot {Id} _ _.

Section Slots.
  Context `{Countable Id}.
  Implicit Types (w : sequence_world Id) (family : array_kind) (x y : Id).

  Definition private_plan header slots x n y :=
    match at_index slots n with
    | Some old => StoreSlot header slots old x n y
    | None => RefuseSlot InvalidSlot y
    end.

  Definition inspect_fill family w (arg : Id * Z * Id) :=
    let '(x,n,y) := arg in
    match family, payloads w !! x with
    | ListPayload, Some (header, PrivateSlots ListPayload slots)
    | TuplePayload, Some (header, PrivateSlots TuplePayload slots) =>
      Some (private_plan header slots x n y)
    | TuplePayload, Some (_, Published TuplePayload _) => Some (RefuseSlot SharedTuple y)
    | _, _ => None
    end.

  Lemma inspect_private family w x header slots n y :
    payloads w !! x = Some (header, PrivateSlots family slots) ->
    inspect_fill family w (x,n,y) = Some (private_plan header slots x n y).
  Proof. intros Hx. by rewrite /inspect_fill Hx; destruct family. Qed.

  Lemma inspect_shared policy w x n y :
    tuple_shared (builder_model policy) w x ->
    inspect_fill TuplePayload w (x,n,y) = Some (RefuseSlot SharedTuple y).
  Proof. intros (header & xs & Hx). by rewrite /inspect_fill Hx. Qed.
End Slots.
