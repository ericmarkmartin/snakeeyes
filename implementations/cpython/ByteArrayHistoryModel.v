From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Codecs.
From SnakeEyes.CPython Require Import ReservePool ByteArrayConcatModel.
From SnakeEyes.Examples.StringMutation Require Import RewriteSlot HistoryEffect.

Section Snapshot.
  Variable interp : loc.
  Variable xs : list byte.

  Definition ac_first_copy w := ac_accept xs false false w.
  Definition ac_history_success w :=
    let mid := ac_first_copy w in
    ac_retire (ac_fresh mid) (ac_accept xs false true mid).
  Definition ac_history_failure w := ac_retire (ac_fresh w) (ac_reject false true (ac_first_copy w)).

  (* The callback runs only if the first snapshot was allocated. Its
     write is observable even if the second allocation fails. *)
  Lemma ac_history_cases w out after :
    history_effect (ac_model interp xs) (ACInput false) (ACInput true) w out after ->
    (out = Returned (ACProduct (ac_fresh w)) ∧ after = ac_history_success w) ∨
    (out = Raised (selected_error interp (ac_pool w)) ∧
      (after = ac_reject false false w ∨ after = ac_history_failure w)).
  Proof.
    intros [(err & Hcall & ->)|(saved & mid & second & final & Hfirst & Hsecond & Hdrop)].
    - destruct (ac_model_outcomes _ _ _ _ _ _ _ Hcall)
        as [[H _]|[[= ->] ->]]; first discriminate. right. split; first done. by left.
    - destruct (ac_model_outcomes _ _ _ _ _ _ _ Hfirst)
        as [[[= ->] ->]|[H _]]; last discriminate.
      destruct (ac_model_outcomes _ _ _ _ _ _ _ Hsecond) as [[-> ->]|[-> ->]];
        destruct Hdrop as [[_ ->] ->]; first by left.
      right. split; first done. by right.
  Qed.

  Lemma ac_history_objects w :
    ac_saved (ac_history_success w) = ac_saved (ac_first_copy w) ∧
    ac_saved (ac_history_failure w) = ac_saved w.
  Proof.
    split; apply delete_insert_id, ac_unused_id.
  Qed.

  Lemma ac_history_distinct w : ac_fresh (ac_first_copy w) ≠ ac_fresh w.
  Proof.
    have Hnone := ac_unused_id (ac_first_copy w).
    intros Heq. rewrite Heq /ac_first_copy /ac_accept /= lookup_insert decide_True // in Hnone.
  Qed.

  Lemma ac_history_payload w :
    let original := ac_head w :: xs in
    ac_saved (ac_history_success w) !! ac_fresh w = Some (original ++ original).
  Proof.
    intros original.
    by rewrite (proj1 (ac_history_objects w)) /ac_first_copy /ac_accept /= lookup_insert_eq.
  Qed.
End Snapshot.
