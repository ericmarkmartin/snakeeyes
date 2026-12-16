From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution CheckGraph.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  Block BlockRuns Lockstep Phases PhaseRuns HeldCalls HeldOrigins HeldGraph HeldFrame
  HeldForecast HeldSource HeldAliases GetterHeap GetterProgram GetterTyping OperandProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety OperandHistory OperandProjection OperandVerification HeldAliasHistory.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.
Local Notation p := (compiled_operands handles symbols_here).
Local Notation m := (stack_semantics p).
Local Notation graph := (method_heap (Aux:=list nat) access_heap).
Local Notation api := (operand_binding handles symbols_here).
Local Notation start w := ((w,[] : list nat),initial_c).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

Definition alias_job self := Held.job p (EchoPlan.value self) (EchoPlan.calls self) [].
Definition alias_saved self := (EchoPlan.locals self,EchoPlan.result self).

(* With Echo itself as argument both calls enter generated code.
   Otherwise, the first call transfers an owned non-callable object
   into the local and the second raises without entering Echo. *)
Theorem saved_alias_verified self w :
  let out := alias_saved self in
  let client := alias_job self in
  let args := EchoPlan.args self in
  let roots := caller_roots Masked.source args in
  (∀ mode post,
    evaluate_block api mode Masked.source args (start w) (λ r t, post r (erase t)) <->
    post (tagged_exit ObjectValue out.2) w) ∧
  (∃ τ, job_finishes client (start w,None) out (((w,out.1),τ),Held.status out)
    ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine client)) NotStuck
    (job_start client) (start w,None)
    (λ actual σ, actual = out ∧ σ.2 = Held.status out ∧ σ.1.1 = (w,out.1) ∧
      preserved initial_c σ.1.2 ∧
      survives_sweep (access_heap w)
        (held_inventory roots (EchoPlan.value self) (EchoPlan.calls self) out) ∧
      block_execution Masked.source api args (start w) out.2 σ.1).
Proof.
  intros out client args roots.
  have Hcap := empty_capacity 1 ltac:(by vm_compute).
  split; first by intros mode post; apply (alias_source _ _ _ _ _ _ _ _ methods_linked).
  destruct (alias_history handles symbols_here self w [] initial_c methods_linked) as [Hall Hex].
  rewrite app_nil_r in Hall,Hex. split.
  - destruct (Hex Hcap) as (τ & Hr & Hp). exists τ.
    split; last done. apply Held.job_exact. by eexists.
  - pose proof (projected_forecast erase (installed symbols_here) operand_effective api _ _
      EchoPlan.checked (project_operands handles symbols_here)) as Hrule.
    have Hlink := methods_linked.
    pose proof (prepared_graph_safe p m graph resources
      (λ γ,method_resources symbols_here (access_extra γ))
      (extended_api (Aux:=list nat) access_api) Masked.source args _ _ _ _ (start w) []
      Hrule (conj methods_linked I) (EchoPlan.prepared self) (access_closed w)
      (ltac:(apply check_roots_exact; by destruct self))
      (ltac:(by iIntros (γ) "H _ _"; iFrame))
      (λ _ γ δ, compiled_operand_link handles symbols_here γ δ)) as Hsafe.
    destruct Hsafe as [Hdone Hsteps]. constructor; last done.
    intros threads [[u τ] err] actual Hrun.
    destruct (Hdone threads _ actual Hrun) as [(He & Hr & Hsweep) Hsource].
    destruct (Hall _ _ _ Hr) as [-> [-> Hp]].
    split; first done. split; first done. split; first done. split; first done. by split.
Qed.
