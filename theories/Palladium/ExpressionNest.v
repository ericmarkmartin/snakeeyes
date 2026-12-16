From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionEffects
  ExpressionProgress ExpressionOwnership ExpressionBoundary ExpressionTyping ExpressionGraph
  ExpressionFrame ExpressionFrameRoots ExpressionTraceOwnership.

Section Suspend.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Local Notation frame := (protected_frame γ heap).

  (* The caller's roots may be included in the callee's runtime policy,
     or held separately throughout the call. The same resources have to
     come back on both normal and exceptional exits. *)
  Definition suspend (outer inner : root_policy Σ W Id) saved (kept : iProp Σ) :=
    ∀ active w err, frame outer (active ++ saved) w err ⊣⊢
      frame inner active w err ∗ kept.

  Lemma suspend_private extra saved :
    suspend (private_roots extra) (private_roots extra) saved (list_roots γ saved).
  Proof.
    intros active w err. rewrite /protected_frame list_roots_app. iSplit.
    - iIntros "[Hs [Ha $]]". iDestruct "Hs" as (rs) "[Hs He]".
      by iApply (recover_ledger with "Hs He Ha").
    - iIntros "[[Hs Ha] Hkeep]". iDestruct "Hs" as (rs) "[Hs He]".
      iDestruct (recover_ledger γ heap extra (active ++ saved) w err _
        with "Hs He [Ha Hkeep]") as "H"; first by rewrite list_roots_app; iFrame.
      by rewrite /protected_frame list_roots_app.
  Qed.

  Lemma suspend_tracing reserve extra saved :
    suspend (tracing_policy heap reserve extra γ)
      (tracing_policy heap (reserve ⊎ list_to_set_disj saved) extra γ) saved emp%I.
  Proof.
    intros active w err. rewrite !tracing_frame list_to_set_disj_app list_roots_app
      big_sepMS_disj_union roots_from_multiset (comm_L _ (list_to_set_disj active)) assoc_L.
    iSplit.
    - iIntros "(? & ? & ? & ? & ?)". by iFrame.
    - iIntros "[(? & ? & [? ?] & ?) _]". by iFrame.
  Qed.
End Suspend.

Section Enter.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable body : expression_body Name Id.
  Variable xs : list Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable inner : root_policy Σ W Id.
  Local Notation table := (body_pool body).
  Local Notation inputs := (body_inputs xs).
  Local Notation args := (input_roots table inputs).
  Local Notation run := (frame_execution body api xs).
  Local Notation typed := (expression_typed api table inputs γ heap inner).
  Local Notation lang := (expression_machine api table inputs).
  Local Notation mark := (tagged_exit (Id:=Id) ObjectValue).

  (* Calls return object identities. A body may compute with scalars,
     provided it converts the final scalar before this boundary. *)
  Definition object_exit (r : expression_result Id) := ∃ out, r = mark out.

  Lemma support_typed_frame code w post :
    lower_frame body xs = Some code ->
    typed post [] code w ->
    (∀ r after, post r after -> object_exit r) ->
    ⊢ supports_expression γ heap inner args w (lift_value ObjectValue run).
  Proof.
    intros Hlower Hty Hobject. iIntros "H". iModIntro.
    iApply bi.persistent_and_sep_1. iSplit.
    - iDestruct (typed_required _ _ _ _ _ _ _ _ _ _ Hty with "H") as %Hsafe.
      iPureIntro. destruct (expression_witness _ _ _ _ _ _ _ Hsafe)
        as (k & r & [after err] & Hsteps & Herr & Hpost).
      destruct (Hobject r after Hpost) as [out ->].
      simpl in Herr. subst err.
      exists (mark out), after. apply lift_value_exact. exists out. split; last done.
      exists code, k. split; first done. by destruct out.
    - iIntros (r after Hrun). apply lift_value_exact in Hrun as (out & (actual & k & Hc & Hsteps) & ->).
      replace actual with code in Hsteps by congruence.
      iMod (typed_replay api table inputs γ heap inner post [] code w (mark out) after Hty
        with "H") as "[H _]".
      { exists k, (mark out), (after,pending out). split; first done. by destruct out. }
      by iModIntro.
  Qed.

  (* All callee inputs are rooted before execution. On unwinding,
     release only those new roots, leaving the caller's temporarily
     suspended roots and the fresh result (or pending error). *)
  Theorem support_nested_call outer held kept code w post (action : effect W Id Id) :
    suspend γ heap outer inner (code_identity body :: held) kept ->
    lower_frame body xs = Some code ->
    Forall (live (heap w)) (body_roots body) ->
    (∀ x, x ∈ xs -> x ∈ held) ->
    typed post [] code w ->
    (∀ r after, post r after -> object_exit r) ->
    (∀ out after, action w out after <-> run w out after) ->
    ⊢ supports_expression γ heap outer held w (lift_value ObjectValue action).
  Proof.
    intros Hsave Hlower Hlive Hxs Htyped Hobj Hagree.
    iIntros "H". iDestruct (protected_live with "H") as %[_ Hheld].
    iMod (acquire_temporaries γ heap outer (args ++ [code_identity body]) held w None
      with "H") as "H".
    { rewrite body_argument_roots. apply Forall_app.
      apply Forall_cons in Hlive as [Hcode Hpool].
      split; last by constructor. apply Forall_app. split; first exact Hpool.
      apply Forall_forall. intros x Hx. rewrite Forall_forall in Hheld.
      exact (Hheld x (Hxs x Hx)). }
    iEval (rewrite -app_assoc (Hsave args)) in "H". iDestruct "H" as "[H Hkeep]".
    iMod (support_typed_frame _ _ _ Hlower Htyped Hobj with "H") as "[%Hen Hrun]".
    iModIntro. iSplit.
    - iPureIntro. destruct Hen as (r & after & Hr).
      apply lift_value_exact in Hr as (out & Hr & ->).
      exists (mark out), after. apply lift_value_exact. exists out. split; [by apply Hagree|done].
    - iIntros (r after Ha). apply lift_value_exact in Ha as (out & Ha & ->).
      iMod ("Hrun" $! (mark out) after with "[]") as "H".
      { iPureIntro. apply lift_value_exact. exists out. split; [by apply Hagree|done]. }
      iCombine "H Hkeep" as "H". iEval (rewrite -(Hsave _ _ _) -app_assoc) in "H".
      iApply (release_temporaries γ heap outer _ (args ++ [code_identity body]) with "[H]").
      by rewrite -app_assoc.
  Qed.
End Enter.
