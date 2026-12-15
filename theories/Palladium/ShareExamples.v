From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Typing Sequences Length
  Callbacks Tactics Examples StateExamples Refinement Shares.

(* Reading y uses its half of the permission. Each alias has its own
   root, so mutating through y needs the half still held by x too.
   The saved scalar survives that mutation. *)
Definition measure_alias :=
  Copy 0 (BindLength 0 (Call AppendSelf 0 (ReturnScalar 0))).

Lemma measure_alias_typed γ η δ :
  typed (Σ := exampleΣ) example_model γ δ objects (sequence_extra 5 γ η)
    (initial γ η 3 receiver_header ListPayload receiver_items (Some StoredLength)) measure_alias
    (saved_post ListPayload [4;4;3] StoredLength γ η).
Proof.
  eapply copy_share with (Γ := []) (Δ := []) (q := 1%Qp).
  eapply bind_share; [reflexivity|reflexivity|done|].
  eapply combine_shares with (Γ := []) (Δ := []) (q := 1%Qp).
  palladium_call (append_operation (Σ := exampleΣ) (Id := nat) 100%Z).
  palladium_step. iIntros (w) "Henv". by iFrame.
Qed.

Example rejoin_before_append :
  state_safe ListPayload measure_alias (saved_exit ListPayload [4;4;3] StoredLength).
Proof.
  eapply derive_state_safety with (Q := saved_post ListPayload [4;4;3] StoredLength);
    [apply measure_alias_typed|apply inspect_saved_exit].
Qed.

(* A copied local may instead take the whole permission. Give it
   back to the original before running a callback that changes the
   tuple's effective length while preserving its stored elements. *)
Definition transfer_alias :=
  Copy 0 (BindLength 0 (Call (Install (Override 7)) 0 (BindLength 1 (ReturnScalar 0)))).

Example transfer_before_override :
  safe_code TuplePayload transfer_alias (λ out, out = Returned 7%Z).
Proof.
  apply derive_code_safety. intros γ η δ. unfold transfer_alias. palladium_step.
  eapply typed_pre; first apply alias_transfer.
  eapply bind_share with (q := 1%Qp); [reflexivity|reflexivity|done|].
  eapply typed_pre; first apply alias_transfer.
  palladium_call (slot_operation (Σ := exampleΣ) (Id := nat)). { apply install_effective. }
  eapply bind_share with (q := 1%Qp); [reflexivity|reflexivity|done|].
  palladium_step. by iIntros (w) "_".
Qed.

Example forget_success_detail :
  safe_code ListPayload measure_alias (λ out, ∃ z, out = Returned z ∧ (0 <= z)%Z).
Proof.
  apply derive_code_safety. intros γ η δ.
  eapply typed_post with (Q := saved_post ListPayload [4;4;3] StoredLength γ η).
  - apply measure_alias_typed.
  - iIntros (w out) "[-> _]". iPureIntro. by exists 2%Z.
Qed.
