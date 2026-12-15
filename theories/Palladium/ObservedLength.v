From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Typing Sequences Length Callbacks
  Initialization Examples Named Correspondence NamedExamples Tactics SharedLength.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* The callback selects the post-call refinement. Reconfigure may
   also remove the effective slot entirely. *)
Inductive size_case : array_kind -> hook -> list nat -> option length_slot -> Prop :=
  | UnchangedCase family : size_case family Keep receiver_items (Some StoredLength)
  | InstalledCase family k : size_case family (Install k) receiver_items (Some k)
  | UnknownCase family : size_case family Reconfigure receiver_items None
  | AppendedCase : size_case ListPayload AppendSelf (receiver_items ++ [3]) (Some StoredLength).

Definition size_program f := NamedFrame [("x",3)] [] (named_alias f).

Section Examples.
  Variable limit : Z.
  Local Notation model := (sequence_model limit 5).
  Local Notation machine := (named_machine (Name := string) model).
  Local Notation post γ η family items known :=
    (observed_sequence limit 5 γ η 3 receiver_header family items known).

  Lemma observe_alias γ η δ family items known :
    typed (Σ := exampleΣ) model γ δ objects (sequence_extra 5 γ η)
      (aliases γ η 3 receiver_header family items known) (ReturnLength 1)
      (post γ η family items known).
  Proof.
    eapply type_observed_size; first reflexivity.
    iIntros (w) "Henv". by rewrite alias_evidence.
  Qed.

  Lemma observe_callback γ η δ family f items known :
    size_case family f items known ->
    typed (Σ := exampleΣ) model γ δ objects (sequence_extra 5 γ η)
      (initial γ η 3 receiver_header family receiver_items (Some StoredLength))
      (alias_then_length f) (post γ η family items known).
  Proof.
    intros Hcase. destruct Hcase.
    - eapply slot_callback with (after := Some StoredLength); last apply observe_alias.
      intros w _ _ Hslot. split; first by exists (Returned tt), w.
      by intros r next [-> ->].
    - eapply slot_callback with (after := Some k); [apply install_effective|apply observe_alias].
    - eapply slot_callback with (after := None); [apply reconfigure_slots|apply observe_alias].
    - palladium_step. palladium_call (append_operation (Σ := exampleΣ) (Id := nat) limit). apply observe_alias.
  Qed.

  Theorem observed_length_adequacy family f items known :
    size_case family f items known ->
    adequate (Λ := machine) NotStuck (size_program f) (initial_state family,None)
      (size_exit limit 5 3 receiver_header family items known).
  Proof.
    intros Hcase. eapply lift_lowered; first reflexivity.
    apply (sequence_state_adequacy limit 5 (starting_heap family) 3 receiver_header family
      receiver_items exampleΣ (alias_then_length f) (λ γ η, post γ η family items known)).
    - apply check_closed_exact. destruct family; vm_compute; reflexivity.
    - by destruct family.
    - apply check_live_exact. by destruct family.
    - intros γ η δ. by apply observe_callback.
    - intros γ η w out. apply observe_exit.
  Qed.

  Definition size_trace family f out σ :=
    rtc (erased_step (Λ := machine))
      ([size_program f],(initial_state family,None)) ([NamedFinished out],σ).

  Corollary observed_length_trace family f items known out σ :
    size_case family f items known -> size_trace family f out σ ->
    size_exit limit 5 3 receiver_header family items known out σ.
  Proof.
    intros Hcase Hrun. have Hsafe := observed_length_adequacy _ _ _ _ Hcase.
    exact (adequate_result _ _ _ _ Hsafe [] _ out Hrun).
  Qed.

  Lemma named_once p σ q τ :
    named_step model p σ q τ -> erased_step (Λ := machine) ([p],σ) ([q],τ).
  Proof.
    intros Hstep. exists []. eapply (step_atomic (Λ := machine) p σ q τ [] [] []); done.
  Qed.

  (* Non-vacuity for each selected successful callback. The length
     operation itself may still raise, for example after a slot removal. *)
  Lemma observed_callback_trace family f after :
    hook_action 5 f 3 (initial_state family) (Returned tt) after ->
    let out := length_result (inspect_length limit 5 after 3) in
    size_trace family f out (after,pending_error out).
  Proof.
    intros Hcall out. unfold size_trace. eapply rtc_l.
    { apply named_once. eapply NCopyStep with (v := 3). done. }
    eapply rtc_l.
    { apply named_once. eapply NCallStep with (v := 3) (r := Returned tt) (after := after);
        [done|exact Hcall]. }
    apply rtc_once, named_once.
    have Heq : pending_error out = Effects.pending (inspect_length limit 5 after 3).
    { unfold out. by destruct (inspect_length limit 5 after 3). }
    rewrite Heq. unfold out. eapply NLengthStep with (v := 3); [done|by apply size_exact].
  Qed.
End Examples.
