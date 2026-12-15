From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop Number Mutation
  ProbeOrder HashProbe TableLookup SetInsertion SetAdd ProbeOverride.

(* Compare the same Python-defined hash and equality callbacks as in
   ProbeOverride. A positive result suffices even if the resident or
   its allocation has disappeared during comparison or finalization. *)
Local Notation walk := (search probes 2 4 h).
Local Notation step := (insertion_step probes 2 4 h).
Local Notation first := (SetInsertion.start probes 2 h).

Definition accepted s := release_resident 4 None (reviewed (hashed s)).
Definition add_failure := release_resident 4 (Some KeyFailure) failure_world.
Definition outcome s : api_result unit failure :=
  match s with HashFailure | EqualityFailure => Raised KeyFailure | _ => Returned tt end.
Definition final s := match s with
  | EqualityFailure => add_failure
  | HashFailure => return_hash HashFailure
  | _ => accepted s
  end.

Lemma true_collision s :
  s ≠ EqualityFailure ->
  effect_at walk (hashed s) (Returned None) (reviewed (hashed s)).
Proof.
  intros Hmode.
  have Hstep : effect_at (step (first (hashed s))) (hashed s)
    (Returned (inr None)) (reviewed (hashed s)).
  { apply (compare_at probes 2 4 h _ _ 0 0 3 true (compared (hashed s))).
    - done.
    - apply equality_success. done.
    - by intros. }
  intros out after. by rewrite /search (run_from_at _ _ _ _ _ Hstep).
Qed.

Lemma throwing_collision :
  effect_at walk (hashed EqualityFailure) (Raised KeyFailure) failure_world.
Proof.
  have Hstep : effect_at (step (first (hashed EqualityFailure))) (hashed EqualityFailure)
    (Raised KeyFailure) failure_world.
  { apply (SetInsertion.comparison_failed probes 2 4 h _ _ 0 0 3 _ (return_equal (hashed EqualityFailure))).
    - done.
    - by apply equality_failure.
    - by intros. }
  intros out after. by rewrite /search (run_from_at _ _ _ _ _ Hstep).
Qed.

Section Add.
  Variable backend : set_backend world nat failure.
  Definition model := inserting probes backend data.
  Local Notation action := (add_key model 2 4).

  Lemma accepted_key s :
    s ≠ HashFailure -> s ≠ EqualityFailure ->
    effect_at action (start s) (Returned tt) (accepted s).
  Proof.
    intros Hhash Hequal out after. change (insert probes backend 2 4 (start s) out after <->
      out = Returned tt /\ after = accepted s).
    by rewrite (insert_at probes backend 2 4 h _ _ _ _ (hash_success s Hhash) (true_collision s Hequal)).
  Qed.

  Lemma failed_equality :
    effect_at action (start EqualityFailure) (Raised KeyFailure) add_failure.
  Proof.
    intros out after. change (insert probes backend 2 4 (start EqualityFailure) out after <->
      out = Raised KeyFailure /\ after = add_failure).
    by rewrite (insert_at probes backend 2 4 h _ _ _ _
      (hash_success EqualityFailure ltac:(done)) throwing_collision).
  Qed.

  Lemma all_additions s : effect_at action (start s) (outcome s) (final s).
  Proof.
    destruct s; try by apply accepted_key.
    - apply chain_error_at. exact hash_failure.
    - apply failed_equality.
  Qed.

  Lemma success_after_removal :
    effect_at action (start RemoveEntry) (Returned tt) (final RemoveEntry) /\
    (forall pair, ~active_pair (contents probes SetTable (final RemoveEntry) 2) pair).
  Proof.
    split; first exact (all_additions RemoveEntry).
    intros pair (i & r & Hrow & _). discriminate Hrow.
  Qed.

  Lemma no_second_comparison :
    effect_at action (start Resize) (Returned tt) (final Resize) /\
    history (final Resize) = history (reviewed (hashed Resize)) ++ [DropResident 4 None].
  Proof. split; [exact (all_additions Resize)|done]. Qed.

  Definition checked := hash_again (final RemoveEntry).

  Lemma lookup_after_removal :
    effect_at (table_lookup probes SetTable 2 4) (final RemoveEntry) (Returned None) checked.
  Proof.
    apply (chain_success_at _ _ h _ checked); first by apply repeated_hash.
    have Hskip : effect_at (probe_step probes SetTable 2 4 h origin) checked
        (Returned (inl (Perturb 3 0 0))) checked.
    { apply immediate_at. done. }
    have Hstop : effect_at (probe_step probes SetTable 2 4 h (Perturb 3 0 0)) checked
        (Returned (inr None)) checked.
    { apply immediate_at. done. }
    intros out after. change (probe probes SetTable 2 4 h origin checked out after <->
      out = Returned None /\ after = checked).
    rewrite (probe_at _ _ _ _ _ _ _ _ _ Hskip) /finish_probe.
    by rewrite (probe_at _ _ _ _ _ _ _ _ _ Hstop).
  Qed.

  Definition add_contains := chain action (λ _, key_call model (ContainsKey SetTable) 2 4).

  Lemma add_then_miss :
    effect_at add_contains (start RemoveEntry) (Returned false) checked.
  Proof.
    apply (chain_success_at _ _ tt _ (final RemoveEntry)); first exact (all_additions RemoveEntry).
    intros out after.
    rewrite (contains_exact probes model SetTable 2 4 (final RemoveEntry) out after).
    apply (chain_success_at _ _ None _ checked); last by intros.
    exact (projected_at probes SetTable fst _ _ _ _ _ lookup_after_removal).
  Qed.

  Lemma no_check_after_failure :
    effect_at add_contains (start EqualityFailure) (Raised KeyFailure) add_failure.
  Proof. apply chain_error_at. exact failed_equality. Qed.
End Add.
