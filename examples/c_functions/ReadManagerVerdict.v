From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Phases PhaseRuns HandlerAssets StatementSlots WithTailRuns
  ReadDuringSafety ReaderManager ReaderManagerSafety CheckedVerdict CheckedManager CheckedManagerSafety.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import HandledClient HandledVerification
  ReadDuringClient ReadManagerClient.

Local Open Scope nat_scope.

Section Binding.
  Variable ptr : pointers nat.
  Variable client api : addr.
  Local Notation valid := (λ v : unit * state, handled_link client api v.2).
  Local Notation impl := (compiled_reads ptr client api).
  Variable σ : state.
  Variable mode : check_body.
  Variable t : handler_stack nat.
  Variable normal : bool.
  Variable old : nat.
  Local Notation work := (selected_work normal).
  Local Notation xs := (probe_inputs work old).

  Theorem tested_client_safe caller :
    handled_link client api σ -> probe_live t work old caller ->
    tested_safe impl (tt,σ) mode t normal old caller.
  Proof.
    intros Hlink Hlive.
    apply (tested_verified _ _ _ _ _ _ _ valid (reads_exact ptr client api)); try done.
    intros Hinv. apply reads_wp.
  Qed.

  (* Each completed run refines the original manager service with
     the predicted verdict. The states agree even if the marker
     is returned illegally or the method itself raises. *)
  Theorem tested_client_projects out τ err :
    handled_link client api σ ->
    job_finishes (tested_job impl mode t xs) ((tt,σ),None) out ((tt,τ),err) <->
      job_finishes (probe_job logical_reader (projected_verdict mode) t xs) (tt,None) out (tt,err)
      ∧ τ = σ.
  Proof.
    intros Hlink.
    exact (iff_trans (tested_agrees impl mode (tt,σ) (reads_exact ptr client api (tt,σ) Hlink)
      t normal old out ((tt,τ),err)) (probe_client_projects ptr client api σ t
        (projected_verdict mode) work old out τ err Hlink)).
  Qed.
End Binding.

Theorem manager_method_verified mode t normal old caller :
  probe_live t (selected_work normal) old caller ->
  tested_safe during_reader (tt,getter_state) mode t normal old caller.
Proof. apply (tested_client_safe _ _ _ _ _ _ _ _ _ getter_linked). Qed.

Example marker_checked mode :
  tested_safe during_reader (tt,getter_state) mode observed_outer false 13 [13;17].
Proof. apply manager_method_verified. unfold probe_live. apply check_roots_exact. by vm_compute. Qed.

Example marker_skipped :
  tested_safe during_reader (tt,getter_state) ReturnActive observed_outer true 17 [17].
Proof. apply manager_method_verified. unfold probe_live. apply check_roots_exact. by vm_compute. Qed.
