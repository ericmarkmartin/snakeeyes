From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Slices.
Require SnakeEyes.Runtime.SliceIndices.
From SnakeEyes.Palladium Require Import Language Sequences ListEdits ListTransfer.

(* Deletion by an empty replacement reuses the existing payload
   slice operation. The optional failure is a pre-commit failure,
   including a possible failure to resize a backing store. *)
Definition cut_range (range : Z * Z) : transfer unit :=
  AssignSlice range.1 range.2 None.
Definition cut_one (n : Z) := (n,(n+1)%Z).
Definition without_item {Id} (items : list Id) n :=
  transfer_items (cut_range (cut_one n)) items [].

Lemma without_item_parts {Id} (items : list Id) n y :
  at_index items n = Some y ->
  ∃ left right, items = left ++ y :: right ∧ Z.of_nat (length left) = n ∧
    without_item items n = left ++ right ∧
    S (length (without_item items n)) = length items.
Proof.
  rewrite /at_index. destruct (n <? 0)%Z eqn:Hneg; first discriminate.
  apply Z.ltb_ge in Hneg. intros Hitem.
  have Hlt : Z.to_nat n < length items by apply nth_error_Some; congruence.
  destruct (nth_error_split _ _ Hitem) as (prefix & suffix & Hitems & Hlen).
  exists prefix, suffix. split; first done. split; first lia.
  have Htake : take (Z.to_nat n) items = prefix by rewrite Hitems -Hlen take_app_length.
  have Hdrop : drop (S (Z.to_nat n)) items = suffix.
  { rewrite Hitems drop_app_ge; last lia. by replace (S (Z.to_nat n) - length prefix) with 1 by lia. }
  have Hlow : low items n = Z.to_nat n by rewrite /low; lia.
  have Hhigh : high items n (n + 1) = S (Z.to_nat n) by rewrite /high /low; lia.
  change (splice items n (n+1) [] = prefix ++ suffix ∧
    S (length (splice items n (n+1) [])) = length items).
  rewrite /splice Hlow Hhigh /= Htake Hdrop Hitems. split; first done.
  rewrite !length_app /=. lia.
Qed.

(* Known-count lowering. The relative index is adjusted once, before
   the payload read. It can remain negative, which is then a miss. *)
Definition pop_index count n := SliceIndices.offset (Z.of_nat count) n.
Lemma pop_in_bounds {Id} (items : list Id) n :
  (∃ y, at_index items (pop_index (length items) n) = Some y) <->
  (-Z.of_nat (length items) ≤ n < Z.of_nat (length items))%Z.
Proof.
  have E j : (∃ y, nth_error items j = Some y) <-> j < length items.
  { rewrite -nth_error_Some. destruct (nth_error _ _); naive_solver. }
  rewrite /at_index /pop_index /SliceIndices.offset.
  destruct (n <? 0)%Z eqn:Hneg; [apply Z.ltb_lt in Hneg|apply Z.ltb_ge in Hneg];
    destruct (Z.ltb _ 0) eqn:Hlow.
  - apply Z.ltb_lt in Hlow. split; [intros [y H]; discriminate|lia].
  - apply Z.ltb_ge in Hlow. rewrite E. lia.
  - apply Z.ltb_lt in Hlow. lia.
  - rewrite E. lia.
Qed.

Section Model.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.

  Definition erase_action range x (w : sequence_state Id) out after :=
    transfer_action (λ _ : unit, fault) (cut_range range) x w out after ∨
    (fallible = true ∧ out = Raised fault ∧ after = w ∧
      ∃ header items, payloads (storage w) !! x = Some (header,Published ListPayload items)).

  Definition erase_model :=
    runtime_layer (sequence_model limit fault) erase_action
      (invoke_length (sequence_model limit fault)).

  Lemma erase_exact range x w header items out after :
    payloads (storage w) !! x = Some (header,Published ListPayload items) ->
    (erase_action range x w out after <->
      (out = Returned tt ∧ after = edit_state w x header (transfer_items (cut_range range) items [])) ∨
      (fallible = true ∧ out = Raised fault ∧ after = w)).
  Proof.
    intros Hrow. rewrite /erase_action
      (transfer_exact (λ _ : unit, fault) (cut_range range) x w header items [] out after Hrow eq_refl).
    naive_solver.
  Qed.
End Model.

Definition pop_outcome {Id} (fault : Id) fallible items n out :=
  out = item_result fault items n ∨ (fallible = true ∧ out = Raised fault).
