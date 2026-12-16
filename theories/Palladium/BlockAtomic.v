From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionMachine
  ExpressionCompiler ExpressionRuns ExpressionOwnership ExpressionTyping ExpressionTraceOwnership
  SortServices SegmentEffect Block BlockCompiler BlockRoots BlockTyping BlockObservation.

(* An internal block may directly return a scalar. Each invocation
   here is a total abstract transition, including the possibility of a
   raised exception. Shared-stack recursion uses BlockWP instead. *)
Section Atomic.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation held := (input_roots table).
  Local Notation terminal inputs out after :=
    (frame (result_roots out ++ held inputs) after (pending out)).
  Local Notation action := (segment_effect api table).
  Local Notation typed := (segments_typed api table γ heap policy AtomicCalls).
  Local Notation runs := (run_segments api table Required).
  Implicit Types post target : expression_result Id -> W -> Prop.

  Lemma segment_replay inputs post code w out after :
    expression_typed api table inputs γ heap policy post [] code w ->
    action inputs code w out after ->
    frame (held inputs) w None ==∗ terminal inputs out after ∗ ⌜post out after⌝.
  Proof.
    intros Htyped [k Hsteps]. eapply (typed_replay _ _ _ _ _ _ _ _ _ _ _ _ Htyped).
    by exists k, out, (after,pending out).
  Qed.

  Lemma segment_continue inputs post code w target :
    expression_typed api table inputs γ heap policy post [] code w ->
    (∀ out after, post out after -> terminal inputs out after -∗ ⌜target out after⌝) ->
    frame (held inputs) w None -∗
    ⌜stack_return api table inputs Required code [] w target⌝.
  Proof.
    intros Htyped Hnext.
    have Hrefine : expression_observation api table inputs Required (Evaluating [] code)
        (w,None) (λ r σ, σ.2 = pending r ∧ post r σ.1) ∧
        (∀ out after, action inputs code w out after -> target out after) ->
        stack_return api table inputs Required code [] w target.
    { intros [Hsafe Hrest]. rewrite -stack_observation in Hsafe. by eapply segment_strengthen. }
    iIntros "H". iApply (bi.pure_mono _ _ Hrefine). rewrite bi.pure_and.
    iSplit.
    - by iApply (typed_required _ _ _ _ _ _ _ _ _ _ Htyped with "H").
    - rewrite !bi.pure_forall. iIntros (out after Hrun). iApply bupd_elim.
      iMod (segment_replay _ _ _ _ _ _ Htyped Hrun with "H") as "[H %Hpost]".
      iModIntro. by iApply Hnext.
  Qed.

  Theorem segments_continue program inputs w post target :
    typed post program inputs w ->
    (∀ out after, post out after -> terminal inputs out after -∗ ⌜target out after⌝) ->
    frame (held inputs) w None -∗ ⌜runs program inputs w target⌝.
  Proof.
    induction program as [code|code rest IH] in inputs,w |- *.
    - apply segment_continue.
    - intros Htyped Hnext. eapply segment_continue; first exact Htyped.
      intros [v|err] t Hpost; last by apply Hnext.
      rewrite (store_local γ heap policy table v inputs t None).
      eapply IH; first exact Hpost.
      iIntros (out after Hp) "H". iApply bupd_elim.
      iMod (release_local γ heap policy table v inputs _ _ _ with "H") as "H".
      iModIntro. by iApply Hnext.
  Qed.

  Theorem segments_replay program inputs w post out after :
    typed post program inputs w ->
    block_effect api table program inputs w out after ->
    frame (held inputs) w None ==∗ terminal inputs out after ∗ ⌜post out after⌝.
  Proof.
    induction program as [code|code rest IH] in inputs,w |- *;
      intros Htyped Hrun; apply segment_possible in Hrun.
    - destruct Hrun as (r & t & Hr & -> & ->). by eapply segment_replay.
    - destruct Hrun as ([v|e] & t & Hr & Hrest).
      + iIntros "H". iMod (segment_replay _ _ _ _ _ _ Htyped Hr with "H") as "[H %Hnext]".
        iEval (rewrite (store_local γ heap policy table v inputs t None)) in "H".
        iMod (IH _ _ Hnext Hrest with "H") as "[H $]".
        by iApply (release_local with "H").
      + destruct Hrest as [<- <-]. exact (segment_replay _ _ _ _ _ _ Htyped Hr).
  Qed.

  Theorem supports_block program inputs w post :
    typed post program inputs w ->
    ⊢ supports_expression γ heap policy (held inputs) w (block_effect api table program inputs).
  Proof.
    intros Htyped. iIntros "H". iModIntro. iApply bi.persistent_and_sep_1. iSplit.
    - iDestruct (segments_continue _ _ _ _ post Htyped with "H") as %Hsafe.
      { intros r t Hp. by iIntros "_". }
      iPureIntro. destruct (block_witness _ _ _ _ _ _ Hsafe) as (r & t & Hr & _).
      by exists r, t.
    - iIntros (out after Hrun).
      by iMod (segments_replay _ _ _ _ _ _ Htyped Hrun with "H") as "[$ _]".
  Qed.
End Atomic.
