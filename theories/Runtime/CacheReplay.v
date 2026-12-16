From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Modules ImportCache
  OptionalStatus OptionalCheck CacheStatus.

(* Specialize only the observations at their actual entry worlds.
   The retirement effects below may still be nondeterministic. *)
Section Replay.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Variable name : O.
  Local Notation ops := (module_ops m).
  Local Notation none := (none_value ops).
  Local Notation release := (release_value ops).
  Local Notation drop := (λ x, release x None).
  Local Notation read := (find m name).
  Local Notation get := (get_module m name).
  Local Notation check := (check_action release get).
  Local Notation option_result := (api_result (option O) E).

  Variable old : O.
  Variable w first : W.
  Hypothesis Hobj : old ≠ none.
  Hypothesis Hfirst : effect_at read w (Returned (Some old)) first.

  Lemma first_read out after :
    get w out after <-> confirm m name old first out after.
  Proof.
    rewrite /get_module (chain_at _ _ _ _ _ Hfirst). destruct (same m old none); [done|done].
  Qed.

  Definition unwind e fault after :=
    ∃ released, release old (Some e) fault released ∧ trim m e released after.

  Lemma failed_init e fault out after :
    effect_at (ensure_initialized m name old) first (Raised e) fault ->
    check w out after <-> out = Raised e ∧ unwind e fault after.
  Proof.
    intros Hinit. split.
    - intros (r & mid & Hget & -> & Hdispose).
      apply first_read in Hget as (final & Hrun & Hrest).
      apply (chain_error_at _ _ _ _ _ Hinit) in Hrun as [-> ->].
      simpl in Hdispose. by subst.
    - intros [-> Hrest]. exists (Raised e),after. split; last done.
      apply first_read. exists fault. split; last done.
      by apply (chain_error_at _ _ _ _ _ Hinit).
  Qed.

  Variable ready seen : W.
  Variable again : option_result.
  Hypothesis Hinit : effect_at (ensure_initialized m name old) first (Returned tt) ready.
  Hypothesis Hread : effect_at read ready again seen.

  Lemma second_read out after :
    get w out after <->
    match again with
    | Returned x => retirement m old x seen out after
    | Raised e => out = Raised e ∧ unwind e seen after
    end.
  Proof.
    rewrite first_read. destruct again as [x|e].
    - destruct out as [obj|e].
      + split.
        * intros (last & Hrun & ->).
          rewrite (chain_at _ _ _ _ _ Hinit) (chain_at _ _ _ _ _ Hread) in Hrun.
          by apply recheck_exact.
        * intros H. exists after. split; last done.
          by rewrite (chain_at _ _ _ _ _ Hinit) (chain_at _ _ _ _ _ Hread) recheck_exact.
      + split.
        * intros (last & Hrun & _).
          rewrite (chain_at _ _ _ _ _ Hinit) (chain_at _ _ _ _ _ Hread) in Hrun.
          exfalso. by eapply recheck_no_error; eassumption.
        * intros H. exfalso. apply (recheck_no_error m old x seen e after). by apply recheck_exact.
    - split.
      + intros (last & Hrun & Hrest).
        rewrite (chain_at _ _ _ _ _ Hinit) in Hrun.
        apply (chain_error_at _ _ _ _ _ Hread) in Hrun as [-> ->]. by split.
      + intros [-> Hrest]. exists seen. split; last done.
        rewrite (chain_at _ _ _ _ _ Hinit). by apply (chain_error_at _ _ _ _ _ Hread).
  Qed.

  Definition observed_status : api_result bool E :=
    match again with
    | Returned None => Returned false
    | Returned (Some fresh) =>
        match same m fresh old with left _ => Returned true | right _ => Returned false end
    | Raised e => Raised e
    end.

  Definition release_path after :=
    match again with
    | Returned None => drop old seen after
    | Returned (Some fresh) => ∃ mid, drop fresh seen mid ∧ drop old mid after
    | Raised e => unwind e seen after
    end.

  (* On either two-hit route the second occurrence is consumed first.
     In the identity case the caller performs the final release. On
     replacement the API performs both, returning a clean miss. *)
  Theorem replay_exact out after :
    check w out after <-> out = observed_status ∧ release_path after.
  Proof.
    split.
    - intros (r & mid & Hget & -> & Hdispose). apply second_read in Hget.
      unfold observed_status,release_path. destruct again as [[fresh|]|e].
      + unfold retirement in Hget. destruct (same m fresh old) as [->|Hne].
        * destruct Hget as [-> Hdrop]. split; first done. by exists mid.
        * destruct Hget as [-> Hdrop]. simpl in Hdispose. by subst.
      + destruct Hget as [-> Hdrop]. simpl in Hdispose. by subst.
      + destruct Hget as [-> Hdrop]. simpl in Hdispose. by subst.
    - intros [-> Hdrop]. have Hsecond := second_read. unfold observed_status. unfold release_path in Hdrop.
      destruct again as [[fresh|]|e].
      + destruct (same m fresh old) as [->|Hne].
        * destruct Hdrop as (mid & Hfirst' & Hlast).
          exists (Returned (Some old)),mid. split; last done. rewrite Hsecond /retirement.
          destruct (same m old old); [done|congruence].
        * exists (Returned None),after. split; last done. rewrite Hsecond /retirement.
          destruct (same m fresh old); [congruence|done].
      + exists (Returned None),after. split; last done. by apply Hsecond.
      + exists (Raised e),after. split; last done. by apply Hsecond.
  Qed.
End Replay.
