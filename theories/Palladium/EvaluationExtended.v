From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects FrameScopes Evaluation VectorArguments.
From SnakeEyes.Palladium Require Import EvaluationSetup EvaluationLease EvaluationVector.

(* The full successful setup contains defaults, optional name tuple
   and vector capacity, temporary function, and the prepared activation. *)
Definition extended_context (A Id : Type) := (Id * (vector_token Id * (Id * A)))%type.

Section Extended.
  Context {W A Id : Type}.
  Variable m : evaluator W A Id Id.
  Local Notation drop := (FrameScopes.release (frames m)).
  Local Notation release_args := (release_vector m).

  Definition prepare_values desc ns args names storage :=
    defer_release (present (prepare_invoke m desc ns args names)) release_args storage.

  Definition finish_values :=
    finish_temporary release_args (λ p, present (finish_invoke m p)).

  Lemma prepared_values desc ns args names storage w out u :
    cleanup release_args storage (present (invoke m desc ns args names)) w out u <->
    with_present (prepare_values desc ns args names storage) finish_values w out u.
  Proof.
    rewrite /prepare_values /finish_values -cleanup_with_present.
    have Heq : ∀ t, present (invoke m desc ns args names) w out t <->
      with_present (present (prepare_invoke m desc ns args names))
        (λ p, present (finish_invoke m p)) w out t.
    { intros t. rewrite -present_chain.
      apply present_equivalent. intros. apply invoke_prepared. }
    split; intros (t & Hrun & Hdrop); exists t; split; [by apply Heq|done|by apply Heq|done].
  Qed.

  Definition prepare_arguments env p defs b :=
    let args := arguments p in
    let desc := Constructor (compiled env) (global_dict env) b (Some defs)
      (keyword_defaults p) (closure p) in
    match vector_keywords args with
    | [] => prepare_values desc (locals env) args None None
    | _ :: _ => chain (make_names m (length (vector_keys args))) (λ names,
        vector_setup m args names (prepare_values desc (locals env) args
          (Some names) (Some (names,length (vector_values args)))))
    end.

  Lemma prepared_arguments env p defs b w out u :
    extended_body m env p defs b w out u <->
    with_present (prepare_arguments env p defs b) finish_values w out u.
  Proof.
    rewrite /extended_body /prepare_arguments.
    destruct (vector_keywords (arguments p)).
    - rewrite -prepared_values. split.
      + intros H. by exists u.
      + by intros (t & H & ->).
    - rewrite /with_present chain_assoc. apply continue_equivalent.
      intros names t r v. rewrite execute_vector.
      eapply iff_trans; last apply setup_then.
      apply vector_setup_equiv. intros. apply prepared_values.
  Qed.

  Definition prepare_extended env p : effect W (option (extended_context A Id)) Id :=
    chain (make_defaults m (defaults p)) (λ defs,
      defer_release (chain (Evaluation.resolve m (global_dict env))
        (prepare_arguments env p defs)) drop defs).

  Definition finish_extended := finish_temporary drop finish_values.

  (* All temporary releases have their original ordering. A missing
     vector can still produce a clear-indicator None. An error during
     argument binding releases every resource acquired before it. *)
  Theorem extended_prepared env p w out u :
    eval_extended m env p w out u <->
    with_present (prepare_extended env p) finish_extended w out u.
  Proof.
    rewrite /eval_extended /with_present /prepare_extended chain_assoc.
    apply continue_equivalent. intros defs t r v.
    eapply iff_trans; last apply (cleanup_with_present _ finish_values drop defs).
    have Heq : ∀ q, chain (Evaluation.resolve m (global_dict env)) (extended_body m env p defs) t r q <->
        with_present (chain (Evaluation.resolve m (global_dict env))
          (prepare_arguments env p defs)) finish_values t r q.
    { intros q. rewrite /with_present chain_assoc. apply continue_equivalent.
      intros. apply prepared_arguments. }
    split; intros (q & Hrun & Hdrop); exists q; split; [by apply Heq|done|by apply Heq|done].
  Qed.

  Definition release_operands (p : extended_context A Id) err w u :=
    ∃ mid, release_args p.2.1 err w mid ∧ drop p.1 err mid u.
  Definition run_values (p : extended_context A Id) := present (finish_invoke m p.2.2).
  Definition release_after_values p := cleanup release_operands p (run_values p).

  Corollary extended_setup env p w out u :
    eval_extended m env p w out u <->
    with_present (prepare_extended env p) release_after_values w out u.
  Proof.
    rewrite extended_prepared /with_present. apply continue_equivalent.
    intros [ctx|] v r t; last done.
    split.
    - intros (released & (finished & Hcall & Hvector) & Hdrop).
      exists finished. split; first done. by exists released.
    - intros (finished & Hcall & released & Hvector & Hdrop).
      exists released. split; last done. by exists finished.
  Qed.
End Extended.
