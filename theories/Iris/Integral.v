From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integral.
From SnakeEyes.Iris Require Import Contract Effects.
Local Open Scope Z_scope.

Section Integral.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable model : integral_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition narrow_spec policy maximum :=
    unary_spec runtime receiver (narrow model policy maximum).

  (* The output binding projects the integer to a bounded return value
     and a separate direction flag. Exceeding the bound preserves success. *)
  Definition overflow_spec :=
    unary_spec runtime receiver (extract model CheckedSigned).

  Lemma run_overflow_known entry p x w n :
    integer_payload model w x = Some n ->
    overflow_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned n⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    intros Hpayload. apply (run_unary_known runtime receiver
      (extract model CheckedSigned) entry p x w (Returned n) w).
    intros out after. by rewrite /extract Hpayload.
  Qed.

  Lemma run_mask maximum entry p x w n :
    integer_payload model w x = Some n ->
    narrow_spec MaskUnsigned maximum entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned (n mod (maximum + 1))⌝ ∗
      receiver p x ∗ runtime w None)%I.
  Proof.
    intros Hpayload. apply (run_unary_known runtime receiver (narrow model MaskUnsigned maximum)
      entry p x w (Returned (n mod (maximum + 1))) w).
    intros out after. by apply mask_known.
  Qed.

  Lemma run_checked policy maximum entry p x w n :
    policy ≠ MaskUnsigned -> integer_payload model w x = Some n -> bounds policy maximum n ->
    narrow_spec policy maximum entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned n⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    intros Hpolicy Hpayload Hfits. apply (run_unary_known runtime receiver
      (narrow model policy maximum) entry p x w (Returned n) w).
    intros out after Hstep. inversion Hstep as
      [e last Hextract| |k last _ Hextract _|k mid e last _ Hextract Hbad _]; subst; try contradiction.
    all: rewrite /extract Hpayload in Hextract; destruct Hextract; intuition congruence.
  Qed.

  Context {I : Type}.
  Variable scalar : I -> Z -> Prop.

  Definition construct_spec kind (entry : binding Σ I (api_result O E)) : iProp Σ :=
    (□ ∀ i n w, ⌜scalar i n⌝ -∗ runtime w None -∗
      run_effect runtime entry i (construct model kind n) w (λ _ _, emp))%I.

  Lemma run_bool entry i n w :
    scalar i n -> construct_spec MakeBool entry -∗ runtime w None -∗
    run entry i (λ out, ⌜out = Returned (boolean model (negb (n =? 0)))⌝ ∗ runtime w None)%I.
  Proof.
    iIntros (Hi) "#Hapi Hw". iPoseProof ("Hapi" $! i n w with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after [-> ->]) "[_ Hw]". by iFrame.
  Qed.
End Integral.
