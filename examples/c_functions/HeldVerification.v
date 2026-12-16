From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns
  HeldCalls HeldGraph HeldSample HeldLiveness GetterHeap GetterTyping.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackGraph
  OperandHistory OperandVerification HeldHistory.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.

Definition held_report choices w log σ (out : Held.answer nat nat) (τ : world * option nat) :=
  let answer := sample_locals choices [] w in
  out = answer.1 ∧ τ.2 = Held.status out ∧
  τ.1.1 = (answer.2,held_log choices w log) ∧ preserved σ τ.1.2 ∧
  survives_sweep (access_heap τ.1.1.1) (inventory choices out).

Section Binding.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_operands ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=list nat) access_heap).
  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].
  Variable choices : list bool.
  Definition held_client := Held.job p 2 (samples choices) [].
  Local Notation machine := (sequential_language (job_machine held_client)).

  Theorem held_safe w log σ :
    linked syms σ ->
    adequate (Λ:=machine) NotStuck (job_start held_client) (((w,log),σ),None)
      (held_report choices w log σ).
  Proof.
    intros Hlink.
    have H : adequate (Λ:=machine) NotStuck (job_start held_client) (((w,log),σ),None)
        (held_exit m graph (sample_pins choices) 2 (samples choices) ((w,log),σ)).
    { apply (held_graph_safe p m graph resources (λ γ, method_resources syms (access_extra γ))
        _ _ _ _ []).
      - apply access_closed.
      - apply sample_pins_live.
      - apply samples_covered.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. apply compiled_operand_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[u τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hrun' & Htrace).
    destruct (proj1 (held_history ptr syms choices [] w log σ Hlink) _ _ _ Hrun')
      as [Hr [Hu Hp]].
    by unfold held_report; cbn [fst snd] in *; subst.
  Qed.

  Theorem held_terminates w log σ :
    let expected := sample_locals choices [] w in
    linked syms σ -> capacity σ (held_space choices w) ->
    ∃ τ, job_finishes held_client (((w,log),σ),None) expected.1
      (((expected.2,held_log choices w log),τ),Held.status expected.1) ∧ preserved σ τ.
  Proof.
    intros expected Hlink Hspace.
    destruct (proj2 (held_history ptr syms choices [] w log σ Hlink) Hspace)
      as (τ & H & Hp).
    exists τ. split; last done. apply Held.job_exact. by eexists.
  Qed.
End Binding.
