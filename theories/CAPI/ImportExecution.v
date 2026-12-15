From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FrameScopes Evaluation Compilation ImportExecution.
From SnakeEyes.Iris Require Import Contract ImportExecution.
From SnakeEyes.CAPI Require Import Unary Binary CString Reference Binding ObjectCall
  AsciiConversion Compilation.

Definition object_call (api : loc) (arg : loc * loc * loc * loc) :=
  Call (Val api) [Val arg.1.1.1; Val arg.1.1.2; Val arg.1.2; Val arg.2].

Definition bytes_call form (api : loc) (arg : (loc * Qp) * loc * (loc * Qp) * (loc * Qp)) :=
  let '(n,h,p,c) := arg in
  match form with
  | NoPaths => call_pair api n.1 h
  | SourcePath => Call (Val api) [Val n.1; Val h; Val p.1]
  | BothPaths => Call (Val api) [Val n.1; Val h; Val p.1; Val c.1]
  end.

Section Execution.
  Context `{!refinedcG Σ}.
  Context {W A O P E T : Type}.
  Variable m : execution_model W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition object_api api :=
    object_spec m runtime receiver (live_argument receiver) (object_binding owned (object_call api)).

  Definition bytes_api form api :=
    bytes_spec m runtime receiver name optional_cstring_fraction form
      (object_binding owned (bytes_call form api)).

  Variable cm : compiler W A O E T.

  Definition published_post p q source key w v :=
    (name p source ∗ name q key ∗ object_post runtime owned (publish m cm source key w) v)%I.

  Definition started (invoke drop : loc) p q source key w v : iProp Σ :=
    (∃ code, ⌜val_to_loc v = Some code⌝ ∗ wp_if_precond code ∗
       ((⌜code = NULL_loc⌝ ∗ published_post p q source key w (val_of_loc NULL_loc)) ∨
        (⌜code.2 <> 0⌝ ∗ WP call_pair invoke q.1 code {{ r,
          ⌜∃ loc, val_to_loc r = Some loc⌝ ∗
          WP call_ptr drop code {{ _, published_post p q source key w r }} }})))%I.

  Lemma published_equiv p q source key w v :
    published m runtime name cm owned pointer_value p q source key w v ⊣⊢
    published_post p q source key w v.
  Proof.
    rewrite /published /Iris.Compilation.compiled_result left_id.
    rewrite /published_post object_post_equiv. done.
  Qed.

  Lemma wp_publish_start make invoke drop p q source key w :
    evaluator_model cm = engine m ->
    compile_api cm runtime owned make -∗ bytes_api NoPaths invoke -∗
    decref_spec runtime owned (release (frames (evaluator_model cm))) drop -∗ loan receiver owned -∗
    name p source -∗ name q key -∗ runtime w None -∗
    WP call_compile make (p,q,i2v 257 i32) {{ started invoke drop p q source key w }}.
  Proof.
    iIntros (Hengine) "Hmake Hinvoke Hdrop Hloan Hp Hq Hw".
    have Hmode : mode (i2v 257 i32) (Some ModuleInput) by exists 257.
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_publish m runtime receiver name optional_cstring_fraction cm mode
      owned pointer_value wp_if_precond
      (projected_binding (call_compile make) id) (projected_binding (bytes_call NoPaths invoke) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p q (i2v 257 i32) (NULL_loc,1%Qp) source key w Hengine Hmode
      with "Hmake Hinvoke Hdrop Hloan [] [] Hp Hq Hw") as "H"; [done|done|].
    iApply (wp_wand with "H"). iIntros (v) "[[%Hv Hnull]|H]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. rewrite -published_equiv.
      iApply "Hnull". iPureIntro. apply val_to_of_loc.
    - iDestruct "H" as (code [Hv Hnz]) "[Ht H]".
      iExists code. iFrame "Ht". iSplit; first done. iRight. iSplit; first done.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iApply (wp_wand with "H"). iIntros (r) "[%Hr Hdrop]". iSplit.
      + iPureIntro. destruct Hr as [[k|] Hr]; [exists k; exact (proj1 Hr)|by exists NULL_loc].
      + iApply (wp_wand with "Hdrop"). iIntros (u) "H". by rewrite -published_equiv.
  Qed.
End Execution.
