From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  Lockstep Phases PhaseRuns Block StoredSelect HeldCalls HeldGraph HeldSample HeldLiveness
  GetterHeap GetterProgram OperandProgram OperandLayout OperandProjected OperandReentry
  OperandSafety.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms NestedSafety
  OperandHistory OperandProjection OperandStorage HeldHistory HeldVerification.

Local Open Scope nat_scope.
Local Notation start w := (((w,[] : list nat),initial_c),None : option nat).
Local Notation target := (held_client handles symbols_here).
Local Notation lexical := (mixed_sample handles symbols_here).
Local Notation binding := (operand_binding handles symbols_here).

(* Project the private saved vector away only after the execution,
   when comparing the block answer with the chosen storage plan. *)
Theorem selected_execution w abort post plan pins :
  with_pins pins abort w = Some plan ->
  (plan_observation twice discard_both (sample_args abort) (request_api binding) active_sample
    (release_operand pins) no_bits plan Possible (start w).1 post <->
    ∃ out t, job_finishes (target [abort;abort]) (start w) out (t,Held.status out) ∧
      post (tagged_exit ObjectValue out.2) t).
Proof.
  intros Hplan. rewrite -(pair_selection handles symbols_here pins abort (start w).1
    plan Possible post methods_linked Hplan).
  exact (twice_job (compiled_operands handles symbols_here) lexical abort
    (sample_execution handles symbols_here abort) _ _).
Qed.

(* The same single nested Echo allocation capacity works for any
   finite number of sequential uses. *)
Theorem executions_verified choices w :
  let expected := sample_locals choices [] w in
  let client := target choices in
  adequate (Λ:=sequential_language (job_machine client)) NotStuck
    (job_start client) (start w) (held_report choices w [] initial_c) ∧
  ∃ τ, job_finishes client (start w) expected.1
    (((expected.2,held_log choices w []),τ),Held.status expected.1) ∧ preserved initial_c τ.
Proof.
  intros expected client. split; first by apply held_safe,methods_linked.
  apply held_terminates; first apply methods_linked.
  exact (capacity_down _ _ _ (held_capacity choices w) (empty_capacity 1 ltac:(by vm_compute))).
Qed.

(* n aliased local results stand between acquiring the descriptor
   and the late exception. Echo's retain log is newest first. *)
Theorem late_exception_verified n :
  let choices := late_failure n in
  let client := target choices in
  let locals := failed_locals n in
  let log := replicate (S n) 13 ++ [14] in
  (∃ τ, job_finishes client (start (Installed false)) locals
    (((Replaced,log),τ),Some 7) ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine client)) NotStuck
    (job_start client) (start (Installed false))
    (λ out σ, out = locals ∧ σ.2 = Some 7 ∧ σ.1.1 = (Replaced,log) ∧
      preserved initial_c σ.1.2 ∧ survives_sweep (access_heap Replaced) (inventory choices out)) ∧
  sweep_keeps (inventory choices locals) ∧ ¬sweep_keeps (without_first n).
Proof.
  intros choices client locals log.
  have H := executions_verified (late_failure n) (Installed false).
  rewrite late_locals held_late_history in H. destruct H as [[Hdone Hsteps] Hterm].
  split; first done. split; last exact (proj2 (late_sweep n)).
  constructor; last done. intros threads [[u τ] e] r Hrun.
  have Hex := Hdone threads _ r Hrun.
  rewrite /held_report late_locals held_late_history in Hex.
  cbn [fst snd] in Hex. destruct Hex as (-> & -> & -> & Hp & Hsafe). done.
Qed.
