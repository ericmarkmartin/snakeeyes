From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CheckGraph Collection Tracing.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns Expression
  GetterHeap GetterTyping OperandProgram OperandTyping OperandSafety HeldCalls HeldGraph HeldSample.

Local Open Scope nat_scope.

Definition sample_job choices := Held.job operand_stack 2 (samples choices) [].
Definition inventory choices := held_inventory (sample_pins choices) 2 (samples choices).

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat)].

(* The total witness and safety proof are separate. The latter
   quantifies over all executions, including every allowed choice. *)
Theorem schedule_safe choices w :
  let client := sample_job choices in
  let expected := sample_locals choices [] w in
  adequate (Λ:=sequential_language (job_machine client)) NotStuck
    (job_start client) (w,None)
    (λ out σ, out = expected.1 ∧ σ = (expected.2,Held.status out) ∧
      survives_sweep (access_heap σ.1) (inventory choices out)) ∧
  job_finishes client (w,None) expected.1 (expected.2,Held.status expected.1).
Proof.
  intros client expected. split; last first.
  { apply Held.job_exact. exists expected.2. split; last done. by apply samples_exact. }
  have Hsafe := held_graph_safe operand_stack operand_semantics access_heap resources
    access_extra 2 (samples choices) (sample_pins choices) w []
    (access_closed w) (sample_pins_live choices w) (samples_covered choices)
    (ltac:(by iIntros (γ) "H _ _"; iFrame)) (λ _ γ δ, linked_operands γ δ).
  destruct Hsafe as [Hdone Hsteps]. constructor; last done.
  intros threads [u e] r Hrun.
  destruct (Hdone threads _ r Hrun) as (He & Hexec & Hsafe).
  cbn [fst snd] in *. apply samples_exact in Hexec as [-> ->]. by subst e.
Qed.

(* A descriptor read, n ordinary calls that all return the same
   identity, then a failing use. Keep the older descriptor local
   through the exception, even when n is zero. *)
Definition late_failure n := false :: (replicate n false ++ [true]).
Definition failed_locals n : Held.answer nat nat := (replicate n 13 ++ [14], Raised 7).

Lemma shadow_steps n rest saved :
  sample_locals (replicate n false ++ rest) saved Replaced =
  sample_locals rest (replicate n 13 ++ saved) Replaced.
Proof.
  induction n as [|n IH] in saved |- *; first done.
  change (sample_locals (replicate n false ++ rest) (13::saved) Replaced =
    sample_locals rest (replicate (S n) 13 ++ saved) Replaced).
  rewrite IH. f_equal. clear IH. induction n; first done. by cbn; f_equal.
Qed.

Lemma late_locals n :
  sample_locals (late_failure n) [] (Installed false) = (failed_locals n, Replaced).
Proof.
  change (sample_locals (replicate n false ++ [true]) [14] Replaced =
    (failed_locals n, Replaced)). by rewrite shadow_steps.
Qed.

Theorem failed_schedule n :
  let client := sample_job (late_failure n) in
  job_finishes client (Installed false,None) (failed_locals n) (Replaced,Some 7) ∧
  survives_sweep (access_heap Replaced) (inventory (late_failure n) (failed_locals n)).
Proof.
  intros client. have H := schedule_safe (late_failure n) (Installed false).
  rewrite late_locals in H. destruct H as [Hsafe Hdone]. split; first done.
  destruct Hdone as (k & Hr).
  destruct (adequate_result _ _ _ _ Hsafe [] (Replaced,Some 7) (failed_locals n)
    (ltac:(apply language.erased_steps_nsteps; by exists k,[]))) as [_ [_ Hsafe']]. done.
Qed.

Definition without_first n := inventory (late_failure n) (replicate n 13,Raised 7).

Local Lemma no_descriptor_input choices :
  14 ∉ Held.inputs (samples choices).
Proof.
  induction choices as [|b more IH].
  { change (14 ∉ ([] : list nat)). rewrite elem_of_nil. tauto. }
  change (14 ∉ ((10::sample_args b) ++ Held.inputs (samples more))).
  rewrite elem_of_app. unfold sample_args. destruct b; cbn [operand_user];
    rewrite !elem_of_cons elem_of_nil; naive_solver.
Qed.

Lemma not_an_input choices :
  14 ∉ Held.inputs (samples choices) ∧ 14 ∉ sample_pins choices.
Proof.
  split; first apply no_descriptor_input. rewrite /sample_pins elem_of_remove_dups elem_of_cons.
  have H := no_descriptor_input choices. naive_solver.
Qed.

(* Removing the earliest result alone changes the trace. All n
   occurrences of 13 and the pending error stay in the inventory. *)
Theorem late_sweep n :
  inventory (late_failure n) (failed_locals n) = without_first n ++ [14] ∧
  sweep_keeps (inventory (late_failure n) (failed_locals n)) ∧
  ¬ sweep_keeps (without_first n).
Proof.
  have Hlast : inventory (late_failure n) (failed_locals n) = without_first n ++ [14].
  { unfold without_first, inventory, held_inventory, held_values, failed_locals.
    cbn [snd fst]. by rewrite -!app_assoc. }
  split; first done. rewrite Hlast.
  destruct (failed_schedule n) as [_ [_ [Hlive _]]].
  rewrite Hlast in Hlive. have Hbefore := proj1 (proj1 (Forall_app _ _ _) Hlive).
  rewrite !only_operand; try done. split; first by rewrite elem_of_app; right; left.
  unfold without_first, inventory, held_inventory, held_values.
  cbn [snd fst]. destruct (not_an_input (late_failure n)) as [Hargs Hpins].
  rewrite !elem_of_app. intros [Hp|[Ha|Ht]]; [by apply Hpins|by apply Hargs|].
  rewrite !elem_of_cons elem_of_replicate in Ht. naive_solver.
Qed.
