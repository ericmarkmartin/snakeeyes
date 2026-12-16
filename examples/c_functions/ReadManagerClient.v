From iris.program_logic Require Import weakestpre adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Phases PhaseRuns HandlerAssets StatementSlots WithTailRuns
  ReadDuringSafety ReaderManager ReaderManagerRuns ReaderManagerSafety.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms HandledClient HandledVerification
  ReadDuringClient.

Local Open Scope nat_scope.

Section Binding.
  Variable ptr : pointers nat.
  Variable client api : addr.
  Local Notation valid := (λ v : unit * state, handled_link client api v.2).
  Local Notation impl := (compiled_reads ptr client api).
  Variable σ : state.
  Variable t : handler_stack nat.
  Variable verdict : probe_truth.
  Variable work old : nat.
  Local Notation xs := (probe_inputs work old).

  (* Two Python method frames can use the same actual C getter
     with different active handlers. The handler stack controls
     the read. The function table and the C state stay fixed. *)
  Theorem probe_client_safe caller :
    handled_link client api σ -> probe_live t work old caller ->
    probe_safe impl (tt,σ) verdict t work old caller.
  Proof.
    intros Hlink Hlive.
    apply (probe_verified _ _ _ _ _ _ _ valid (reads_exact ptr client api)); try done.
    intros Hinv. apply reads_wp.
  Qed.

  Theorem probe_client_projects out τ err :
    handled_link client api σ ->
    job_finishes (probe_job impl verdict t xs) ((tt,σ),None) out ((tt,τ),err) <->
      job_finishes (probe_job logical_reader verdict t xs) (tt,None) out (tt,err) ∧ τ = σ.
  Proof.
    intros Hlink. rewrite (probe_complete impl (tt,σ) (reads_exact ptr client api (tt,σ) Hlink)).
    rewrite (probe_complete _ _ (logical_reader_exact tt)). naive_solver.
  Qed.
End Binding.

Theorem manager_getter_verified t verdict work old caller :
  probe_live t work old caller ->
  probe_safe during_reader (tt,getter_state) verdict t work old caller.
Proof. apply (probe_client_safe _ _ _ _ _ _ _ _ _ getter_linked). Qed.

(* Before assignment, the third local is the caught exception
   already retained by the caller. It is overwritten with the
   outer handler before work raises this same exception. *)
Example retained_old_target verdict :
  probe_safe during_reader (tt,getter_state) verdict observed_outer 56 13 [13].
Proof. apply manager_getter_verified. unfold probe_live. apply check_roots_exact. by vm_compute. Qed.

(* Entry, the body and exit all read the same outer exception.
   A truth service that would raise is never used after success. *)
Example three_getters :
  probe_safe during_reader (tt,getter_state) FailTruth observed_outer 52 17 [17].
Proof. apply manager_getter_verified. unfold probe_live. apply check_roots_exact. by vm_compute. Qed.
