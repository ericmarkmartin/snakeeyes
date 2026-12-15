From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length LengthConversion ExceptionFilter LengthHint.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods LengthConversion
  OperatorPhase ExceptionFilter.
From SnakeEyes.Iris Require Import HintResult LengthHint Realization RealizeEffects RealizeFilter.

Lemma realize_optional_binding {Σ A B}
    (some : binding Σ A B) (none : binding Σ unit B) :
  realizable some -> realizable none -> realizable (optional_binding some none).
Proof. intros Hsome Hnone [x|] Φ; [apply Hsome|apply (Hnone tt)]. Qed.

Section Realize.
  Context {Σ : gFunctors} {O E : Type} {maximum : Z}.
  Variable default : length_value maximum.
  Local Notation len := (length_value maximum).
  Local Notation result := (api_result len E).
  Local Notation operation := (binding Σ O result).

  Variable drop : binding Σ O unit.
  Variable fail : binding Σ length_fault result.
  Variable invalid : operation.
  Variable inspect : binding Σ O hint_view.
  Hypothesis Hdrop : realizable drop.
  Hypothesis Hfail : realizable fail.

  Lemma realize_finish : realizable (finish_binding maximum drop fail).
  Proof.
    iIntros ([x n] Φ) "H".
    iEval (rewrite /finish_binding /=) in "H".
    destruct (classify_length maximum n) as [v|[]].
    - iMod (Hdrop x _ with "H") as (_) "H". by iExists (Returned v).
    - iMod (Hdrop x _ with "H") as (_) "H". by iApply Hfail.
    - iMod (Hfail LengthOverflow _ with "H") as (out) "H".
      iMod (Hdrop x _ with "H") as (_) "H". by iExists out.
  Qed.

  Lemma realize_check kind :
    realizable invalid -> realizable (check default drop fail invalid kind).
  Proof.
    intros Hbad. destruct kind as [|n|]; rewrite /check.
    - apply realize_cleanup; [apply realize_pure|done].
    - destruct (n <? -(maximum+1))%Z.
      + apply realize_cleanup; last done. by apply realize_reindex.
      + apply realize_reindex, realize_finish.
    - by apply realize_cleanup.
  Qed.

  Lemma realize_validate :
    realizable inspect -> realizable invalid ->
    realizable (convert_binding default inspect drop fail invalid).
  Proof.
    iIntros (Hinspect Hbad x Φ) "H".
    iMod (Hinspect x _ with "H") as (kind) "H".
    by iApply (realize_check kind Hbad).
  Qed.

  Variable measure : binding Σ O (api_result (option len) E).
  Variable lookup : binding Σ O (api_result (option O) E).
  Variable invoke : binding Σ O (api_result O E).
  Variable test : binding Σ E bool.
  Variable clear : binding Σ E unit.
  Variable decode : operation.

  Lemma realize_estimate :
    realizable measure -> realizable lookup -> realizable invoke ->
    realizable test -> realizable clear -> realizable decode ->
    realizable (entry default measure lookup invoke drop test clear decode).
  Proof.
    intros Hmeasure Hlookup Hinvoke Htest Hclear Hdecode x Φ.
    apply (realize_chain (filter_binding measure test clear)
      (secondary_binding default lookup invoke drop test clear decode x)).
    - by apply realize_filter.
    - apply realize_optional_binding; first apply realize_pure.
      apply realize_reindex, realize_chain; first done.
      apply realize_optional_binding; last apply realize_pure.
      apply realize_chain.
      + apply realize_catch; try done. by apply realize_cleanup.
      + apply realize_optional_binding; [done|apply realize_pure].
  Qed.
End Realize.
