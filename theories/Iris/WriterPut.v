From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Writer.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods OperatorPhase Writer.

Section Put.
  Context {Σ : gFunctors} {W R O E : Type}.
  Variable m : writer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable access : O -> iProp Σ.
  Variable private damaged : R -> text -> iProp Σ.
  Local Notation status := (api_result unit E).
  Local Notation fragment := (api_result text E).
  Local Notation loan := (accepted_ref access).
  Variable push : binding Σ (R * option O * text) status.

  Definition written data (out : status) : fragment :=
    match out with Returned _ => Returned data | Raised e => Raised e end.
  Definition push_spec :=
    (□ ∀ r prefix source data w, loan source -∗ private r prefix -∗ runtime w None -∗
      run_effect runtime push (r,source,data) (Writer.append m prefix source data) w
        (λ out _, loan source ∗ state private damaged r prefix (written data out)))%I.

  Definition emit source data (r : R) :=
    Bind.invoke push (r,source,data) (λ out, finish (written data out)).

  Theorem put_rule source data :
    push_spec -∗ step_spec runtime private damaged (put m source data)
      (loan source) (emit source data).
  Proof.
    iIntros "#Hpush !>" (r prefix w) "Hs Hr Hw".
    iApply (run_wand with "(Hpush Hs Hr Hw)"). iIntros (out) "H".
    iDestruct "H" as (final Hput) "[[Hs Hr] Hw]".
    iExists final. iSplit; first by iPureIntro; exists out.
    by destruct out; iFrame.
  Qed.

  Lemma literal data (P : iProp Σ) :
    push_spec -∗ step_spec runtime private damaged (put m None data) P (emit None data).
  Proof.
    iIntros "#Hpush !>" (r prefix w) "HP Hr Hw".
    iPoseProof (put_rule None data with "Hpush") as "#H".
    iApply (run_effect_wand with "(H [] Hr Hw)"); first done.
    iIntros (out mid _) "[_ Hs]". by iFrame.
  Qed.

  Variable code : R -> program Σ fragment.
  Variable action : instruction W E.

  Lemma frame (P Q : iProp Σ) :
    step_spec runtime private damaged action P code -∗
    step_spec runtime private damaged action (Q ∗ P) code.
  Proof.
    iIntros "#Hstep !>" (r prefix w) "[HQ HP] Hr Hw".
    iApply (run_effect_wand with "(Hstep HP Hr Hw)").
    by iIntros (out mid _) "[HP Hr]"; iFrame.
  Qed.
End Put.
