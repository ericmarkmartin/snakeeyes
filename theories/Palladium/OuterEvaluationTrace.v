From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace FrameScopes Evaluation VectorArguments.
From SnakeEyes.Palladium Require Import EvaluationEntry EvaluationSetup EvaluationLease EvaluationVector
  EvaluationExtended EvaluationTrace ThunkEvaluation OuterEvaluation.

(* Only the releases that this fixture can perform have to defer
   finalization. The general factorization places no such condition. *)
Definition defers_outer (sc : thunk_scopes) :=
  ∀ x w err u, x ∈ [10;15;16] -> FrameScopes.release sc x err w u <-> u = w.

Definition has_vector_space (named space : bool) := if named then space else true.

Definition loaded_context named space :=
  if has_vector_space named space then Some (prepared_outer named) else None.

Definition extended_answer named space w : api_result (option nat) nat :=
  if has_vector_space named space then
    match outer_result_id named w with
    | Returned x => Returned (Some x)
    | Raised e => Raised e
    end
  else Returned None.
Definition extended_world named space w :=
  if has_vector_space named space then outer_result_world named w else w.

Section Trace.
  Variable sc : thunk_scopes.
  Variable space : bool.
  Local Notation engine := (outer_engine sc space).
  Local Notation env := extended_environment.
  Local Notation desc := (Constructor 9 11 11 (Some 16) None None).
  Local Notation drop := (FrameScopes.release sc).
  Hypothesis Hdrop : defers_outer sc.

  Lemma outer_function named w :
    effect_at (present (prepare_invoke engine desc 11
      (arguments (extended_inputs named)) (supplied_names named)))
      w (Returned (Some (10,outer_site (supplied_values named)))) w.
  Proof.
    apply (chain_success_at _ _ (10,outer_site (supplied_values named)) w w); last done.
    apply (chain_success_at _ _ 10 w w); first done.
    by apply temporary_ready, assigned_values.
  Qed.

  Lemma prepared_outer_arguments named w :
    effect_at (prepare_arguments engine env (extended_inputs named) 16 11) w
      (Returned (if has_vector_space named space then Some (prepared_outer named).2 else None)) w.
  Proof.
    destruct named.
    - apply (chain_success_at _ _ 15 w w); first done.
      destruct space.
      + apply (vector_ready _ _ _ _ w w w).
        * intros ok t. split; [by intros [_ H]|by intros [-> ->]].
        * intros t. split; [by intros (_ & _ & _ & ->)|by intros ->].
        * apply deferred_ready. exact (outer_function true w).
      + apply (vector_unavailable _ _ _ _ w w).
        { intros ok t. split; [by intros [_ H]|by intros [-> ->]]. }
        intros t. by apply Hdrop; set_solver.
    - apply deferred_ready. exact (outer_function false w).
  Qed.

  Lemma extended_load named w :
    effect_at (prepare_extended engine env (extended_inputs named))
      w (Returned (loaded_context named space)) w.
  Proof.
    apply (chain_success_at _ _ 16 w w); first done.
    have Hresolve : effect_at (Evaluation.resolve engine 11) w (Returned 11) w.
    { by apply (chain_success_at _ _ (Some 11) w w). }
    have Hrun := chain_success_at _ (prepare_arguments engine env (extended_inputs named) 16)
      _ _ _ _ _ Hresolve (prepared_outer_arguments named w).
    rewrite /loaded_context. destruct (has_vector_space named space).
    - apply deferred_ready. done.
    - eapply deferred_absent; first exact Hrun. intros t. by apply Hdrop; set_solver.
  Qed.

  Lemma extended_release named w err u :
    release_operands engine (prepared_outer named) err w u <-> u = w.
  Proof.
    rewrite /release_operands /prepared_outer /=. split.
    - intros (mid & Hv & Hd). apply Hdrop in Hd; last set_solver. subst u.
      destruct named; last done.
      destruct Hv as (t & Hnames & _ & ->). apply Hdrop in Hnames; [done|set_solver].
    - intros ->. exists w. split; last by apply Hdrop; set_solver.
      destruct named; last done. exists w. split; [by apply Hdrop; set_solver|done].
  Qed.

  Lemma evaluated_outer named w :
    effect_at (eval_extended engine env (extended_inputs named)) w
      (extended_answer named space w) (extended_world named space w).
  Proof.
    intros out u. rewrite extended_setup /with_present
      (chain_at _ _ _ _ _ (extended_load named w)) /loaded_context
      /extended_answer /extended_world.
    destruct (has_vector_space named space); last done.
    have Hrun : effect_at (finish_invoke engine (prepared_outer named).2.2) w
        (outer_result_id named w) (outer_result_world named w).
    { eapply cleanup_at; first apply outer_returns.
      intros t. by apply Hdrop; set_solver. }
    eapply cleanup_at; last by apply extended_release.
    rewrite /run_values /present.
    destruct (outer_result_id named w).
    - by eapply chain_success_at; first exact Hrun.
    - by apply chain_error_at.
  Qed.
End Trace.
