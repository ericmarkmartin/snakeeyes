From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Typing Safety Sequences Length
  Callbacks Measurements Tactics Examples.

(* The heap observation is made on the final machine state, after the
   local roots have been dropped. The payload can still contain cycles. *)
Definition visible_sequence (w : sequence_state nat) family items k :=
  payloads (storage w) !! 3 = Some (receiver_header,Published family items) ∧
  object_at (objects w) 3 (sequence_record receiver_header (Published family items)) ∧
  items_live (storage w) items ∧ effective_slot w 3 = Some k.

Definition saved_post family items k γ η :
    postcondition exampleΣ (sequence_state nat) nat :=
  λ w out, (⌜out = Returned 2%Z⌝ ∗
    evidence (aliases γ η 3 receiver_header family items (Some k)) w)%I.

Definition saved_exit family items k out σ :=
  out = Returned 2%Z ∧ exit_valid objects out σ ∧ visible_sequence σ.1 family items k.

Lemma inspect_saved_exit family items k γ η after out :
  graph_runtime objects γ id (sequence_extra (Σ := exampleΣ) 5 γ η) after (pending_error out) -∗
  saved_post family items k γ η after out -∗
  ⌜saved_exit family items k out (after,pending_error out)⌝.
Proof.
  iIntros "Hr [%Heq Henv]". subst out.
  iDestruct (graph_exit objects exampleΣ γ (sequence_extra 5 γ η) after (Returned 2%Z)
    with "Hr") as %Hvalid.
  iEval (rewrite alias_evidence) in "Henv". iDestruct "Henv" as "[Hpub %Hslot]".
  iDestruct (observe_sequence with "Hr Hpub") as %[Hconsistent Hrow].
  iPureIntro. split; first done. split; first done.
  have Hobj := Hconsistent _ _ _ Hrow.
  split; first done. split; first exact Hobj. split.
  - exact (published_items_live _ _ _ _ _ (proj1 (proj2 Hvalid)) Hobj).
  - destruct (class_from_payload _ _ _ _ _ Hconsistent Hrow) as (d & Hd & Hclass).
    by rewrite /effective_slot Hd Hclass.
Qed.

Example saved_list_and_self_edge :
  state_safe ListPayload (measure_twice AppendSelf (ReturnScalar 1))
    (saved_exit ListPayload [4;4;3] StoredLength).
Proof.
  eapply derive_state_safety with (Q := saved_post ListPayload [4;4;3] StoredLength);
    last apply inspect_saved_exit.
  intros γ η δ. eapply measure_append; first done.
  palladium_step. iIntros (w) "Henv". by iFrame.
Qed.

Example saved_tuple_and_changed_slot :
  state_safe TuplePayload (measure_twice (Install (Override 7)) (ReturnScalar 1))
    (saved_exit TuplePayload [4;4] (Override 7)).
Proof.
  eapply derive_state_safety with (Q := saved_post TuplePayload [4;4] (Override 7));
    last apply inspect_saved_exit.
  intros γ η δ. eapply measure_override; [done|done|].
  palladium_step. iIntros (w) "Henv". by iFrame.
Qed.

Example pending_live_after_abort :
  state_safe TuplePayload (alias_then_length AbortCall)
    (λ out σ, out = Raised 5 ∧ σ.2 = Some 5 ∧ heap_closed (objects σ.1) ∧ live (objects σ.1) 5).
Proof.
  eapply derive_state_safety with (Q := λ _ _, observed (λ out, out = Raised 5)).
  - intros γ η δ. apply abort_alias.
  - iIntros (γ η after out) "Hr %Heq". subst out.
    iDestruct (graph_exit objects exampleΣ γ (sequence_extra 5 γ η) after (Raised 5)
      with "Hr") as %[_ [Hclosed Hlive]].
    iPureIntro. split; first done. split; first done. split; first done. by apply Hlive.
Qed.
