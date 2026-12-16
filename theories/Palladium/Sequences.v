From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Length.
From SnakeEyes.Palladium Require Import Language.

(* An instance of the untyped machine. A single table summarizes the
   effective slot of each class. Having tuple storage alone never
   selects a slot. *)
Inductive length_slot := StoredLength | Override (answer : nat) | RaisingLength.

(* A known method can fail without returning a numeric candidate.
   This is separate from a missing slot, an unknown effective method
   and a candidate that exceeds the configured result bound. *)
Definition slot_count (k : length_slot) (stored : nat) : option nat :=
  match k with
  | StoredLength => Some stored
  | Override n => Some n
  | RaisingLength => None
  end.

Inductive hook := Keep | Install (slot : length_slot) | Reconfigure | AppendSelf | AbortCall
  | ClearList | InspectRecord | MayFail | TryAppendSelf.

Record sequence_state (Id : Type) `{Countable Id} := SequenceState {
  storage : sequence_world Id;
  slots : gmap Id length_slot
}.
Arguments sequence_state _ {_ _}.
Arguments SequenceState {Id _ _} _ _.
Arguments storage {Id _ _} _.
Arguments slots {Id _ _} _.

Section Model.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Local Notation world := (sequence_state Id).
  Implicit Types (x : Id) (w : world).

  Definition objects w := sequence_heap (storage w).

  Definition effective_slot w x :=
    match objects w !! x with
    | Some (Some d) => slots w !! class_id d
    | _ => None
    end.

  Definition checked_length n : api_result (length_value limit) Id :=
    match decide (0 <= Z.of_nat n <= limit)%Z with
    | left bound => Returned (make_length _ bound)
    | right _ => Raised fault
    end.

  Definition checked_slot k stored :=
    match slot_count k stored with
    | Some n => checked_length n
    | None => Raised fault
    end.

  Definition slot_result k x w :=
    match k with
    | RaisingLength => Raised fault
    | Override n => checked_length n
    | StoredLength =>
        match payloads (storage w) !! x with
        | Some (_,Published _ items) => checked_length (length items)
        | _ => Raised fault
        end
    end.

  Definition inspect_length w x :=
    match effective_slot w x with
    | None => Raised fault
    | Some k => slot_result k x w
    end.

  Definition install_slot w x k :=
    match objects w !! x with
    | Some (Some d) => SequenceState (storage w) (<[class_id d := k]> (slots w))
    | _ => w
    end.

  Definition append_self w x header items :=
    SequenceState (put_payload (storage w) x header (Published ListPayload (items ++ [x]))) (slots w).

  Definition clear_payload w x header :=
    SequenceState (put_payload (storage w) x header (Published ListPayload [])) (slots w).

  Definition item_result (items : list Id) (n : Z) : api_result Id Id :=
    match at_index items n with Some y => Returned y | None => Raised fault end.

  (* Raw storage access requires a published sequence. It takes an
     unadjusted index. There is no lookup of __getitem__ here. *)
  Definition item_action n x w out after :=
    ∃ header family items, payloads (storage w) !! x = Some (header,Published family items) ∧
      out = item_result items n ∧ after = w.

  Definition hook_action f x w (out : api_result unit Id) after :=
    match f with
    | Keep => out = Returned tt ∧ after = w
    | Install k => out = Returned tt ∧ after = install_slot w x k
    | Reconfigure => out = Returned tt ∧ storage after = storage w
    | AppendSelf =>
        ∃ header items, payloads (storage w) !! x = Some (header,Published ListPayload items) ∧
          out = Returned tt ∧ after = append_self w x header items
    | TryAppendSelf =>
        ∃ header items, payloads (storage w) !! x = Some (header,Published ListPayload items) ∧
          ((out = Returned tt ∧ after = append_self w x header items) ∨
           (out = Raised fault ∧ after = w))
    | AbortCall => out = Raised fault ∧ after = w
    | MayFail => (out = Returned tt ∨ out = Raised fault) ∧ after = w
    | InspectRecord => live (objects w) x ∧ out = Returned tt ∧ after = w
    | ClearList =>
        ∃ header items, payloads (storage w) !! x = Some (header,Published ListPayload items) ∧
          out = Returned tt ∧ after = clear_payload w x header
    end.

  Definition sequence_model : runtime_model world Id length_slot hook :=
    RuntimeModel limit effective_slot (λ _ w e after, e = fault ∧ after = w)
      (λ k x w out after, out = slot_result k x w ∧ after = w) hook_action item_action (λ _ e, e = fault).

  Lemma size_exact x w out after :
    size_action sequence_model x w out after <-> out = inspect_length w x ∧ after = w.
  Proof.
    split.
    - intros [e final Hnone [-> ->]|k result final Hk [-> ->]];
        rewrite /inspect_length; simpl in *; by rewrite ?Hnone ?Hk.
    - intros [-> ->]. rewrite /inspect_length. destruct (effective_slot w x) as [k|] eqn:Hk.
      + eapply Dispatch with (s := k); done.
      + by apply Missing.
  Qed.

  Lemma inspection_failure w x e : inspect_length w x = Raised e -> e = fault.
  Proof.
    rewrite /inspect_length. destruct (effective_slot w x) as [k|]; last by intros [= <-].
    rewrite /slot_result. destruct k as [|n|].
    - destruct (payloads (storage w) !! x) as [[header [family slots|family items]]|];
        try by intros [= <-].
      rewrite /checked_length. destruct (decide _); by intros [= <-].
    - rewrite /checked_length. destruct (decide _); by intros [= <-].
    - by intros [= <-].
  Qed.

  Lemma checked_value n :
    (Z.of_nat n <= limit)%Z -> length_result (checked_length n) = Returned (Z.of_nat n).
  Proof. intros Hbound. rewrite /checked_length. destruct (decide _); [done|lia]. Qed.

  Lemma class_from_payload w x header family items :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published family items) ->
    ∃ d, object_at (objects w) x d ∧ class_id d = sequence_class header.
  Proof.
    intros Hvalid Hrow. exists (sequence_record header (Published family items)).
    split; first exact (Hvalid _ _ _ Hrow).
    rewrite /sequence_record /= initialized_full. by destruct family.
  Qed.

  Lemma published_length w x header family items k :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published family items) ->
    slots w !! sequence_class header = Some k ->
    inspect_length w x = checked_slot k (length items).
  Proof.
    intros Hvalid Hrow Hslot.
    destruct (class_from_payload w x header family items Hvalid Hrow) as (d & Hd & Hclass).
    rewrite /inspect_length /effective_slot Hd Hclass Hslot /slot_result. by rewrite Hrow; destruct k.
  Qed.

  Lemma published_number w x header family items k n :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published family items) ->
    slots w !! sequence_class header = Some k ->
    slot_count k (length items) = Some n ->
    inspect_length w x = checked_length n.
  Proof.
    intros Hvalid Hrow Hslot Hcount.
    by rewrite (published_length w x header family items k Hvalid Hrow Hslot) /checked_slot Hcount.
  Qed.

  Lemma install_effect w x header family items k :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published family items) ->
    storage (install_slot w x k) = storage w ∧
    slots (install_slot w x k) !! sequence_class header = Some k.
  Proof.
    intros Hvalid Hrow.
    destruct (class_from_payload w x header family items Hvalid Hrow) as (d & Hd & Hclass).
    by rewrite /install_slot Hd Hclass /= lookup_insert_eq.
  Qed.
End Model.

Definition alias_then_length f : code hook := Copy 0 (Call f 0 (ReturnLength 1)).
