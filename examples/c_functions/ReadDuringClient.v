From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Phases PhaseRuns PhaseWP HandlerAssets
  StatementSlots WithTailRuns HandledProgram ReadDuring ReadDuringRuns ReadDuringSafety.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms NullaryForward
  NullableForward HandledClient HandledVerification.

Local Open Scope nat_scope.

Section Service.
  Variable ptr : pointers nat.
  Variable client api : addr.
  Definition compiled_reads : scope_reader (unit * state) :=
    λ t,handled_client ptr client api (λ _,t).
  Local Notation valid := (λ v : unit * state, handled_link client api v.2).

  Lemma reads_exact v : valid v -> exact_reads compiled_reads v.
  Proof.
    intros Hvalid t x u. destruct v as [w σ].
    rewrite /compiled_reads (handled_raw ptr client api _ w σ _ _ _ Hvalid). naive_solver.
  Qed.

  Lemma reads_wp `{!invGS Σ, !ghost_varG Σ (machine_state (unit * state) nat)}
      δ t v err Φ :
    valid v -> machine_token δ (v,err) -∗
    (machine_token δ (v,err) -∗ Φ (visible_handler t)) -∗ job_wp δ (compiled_reads t) Φ.
  Proof.
    destruct v as [w ρ]. intros [Hfn Hapi].
    iIntros "Ht H". iApply (nullable_wp ptr api (λ _ : unit,visible_handler t)
      client _ (handled_forwards api) ρ Hfn Hapi δ w err with "Ht H").
  Qed.

  (* Every reader call takes the scope selected by its current
     statement. The implementation borrows this scope and returns
     the same C state, even through an exceptional cleanup. *)
  Theorem observed_client_safe σ s replace work reader cleanup :
    handled_link client api σ -> observing_live s work reader cleanup ->
    observed_safe compiled_reads (tt,σ) s replace work reader cleanup.
  Proof.
    intros Hlink Hlive.
    apply (read_during_safe _ _ _ _ _ _ _ valid reads_exact); try done.
    intros Hinv. apply reads_wp.
  Qed.

  Theorem observed_client_projects σ s replace work reader cleanup out τ err :
    handled_link client api σ ->
    let xs := observed_locals work reader cleanup in
    job_finishes (read_job compiled_reads s replace xs) ((tt,σ),None) out ((tt,τ),err) <->
      job_finishes (read_job logical_reader s replace xs) (tt,None) out (tt,err) ∧ τ = σ.
  Proof.
    intros Hlink xs. rewrite (read_completions _ _ _ _ _ (reads_exact (tt,σ) Hlink)).
    rewrite (read_completions _ _ _ _ _ (logical_reader_exact tt)). naive_solver.
  Qed.
End Service.

Definition during_reader := compiled_reads handles 128%Z 144%Z.

Theorem read_and_cleanup_verified s replace work reader cleanup :
  observing_live s work reader cleanup ->
  observed_safe during_reader (tt,getter_state) s replace work reader cleanup.
Proof. apply (observed_client_safe _ _ _ _ _ _ _ _ _ getter_linked). Qed.

Example replacing_kept_read :
  observed_safe during_reader (tt,getter_state) observed_outer true 56 52 52 ∧
  observed_safe during_reader (tt,getter_state) observed_outer false 56 52 52 ∧
  observed_safe during_reader (tt,getter_state) observed_outer true 56 56 52 ∧
  observed_safe during_reader (tt,getter_state) observed_outer false 56 56 52.
Proof.
  split; last (split; last split).
  all: apply read_and_cleanup_verified; unfold observing_live; apply check_roots_exact; by vm_compute.
Qed.
