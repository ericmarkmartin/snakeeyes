From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text AsciiConversion.
From SnakeEyes.Iris Require Import Contract.

Section Compare.
  Context {Σ : gFunctors} {P : Type}.
  Variable read : option Z -> P -> text -> iProp Σ.

  Definition compare_spec count (entry : binding Σ (P * P) Z) : iProp Σ :=
    (□ ∀ p q s t, read count p s -∗ read count q t -∗
       run entry (p,q) (λ result,
          ⌜result = compare_bytes count s t⌝ ∗ read count p s ∗ read count q t))%I.

  Lemma run_equal count entry p q s t :
    lower <$> clip count s = lower <$> clip count t ->
    compare_spec count entry -∗ read count p s -∗ read count q t -∗
    run entry (p,q) (λ result, ⌜result = 0⌝ ∗ read count p s ∗ read count q t)%I.
  Proof.
    iIntros (Hsame) "#Hapi Hp Hq". iApply (run_wand with "(Hapi Hp Hq)").
    iIntros (result) "(-> & $ & $)". iPureIntro. by apply equal_folded.
  Qed.
End Compare.

Section Numbers.
  Context {Σ : gFunctors} {P A V E : Type}.
  Variable half : Z.
  Variable read : P -> text -> iProp Σ.
  Variable slot : A -> iProp Σ.
  Variable written : A -> P -> nat -> iProp Σ.
  Variable radix : V -> Z -> Prop.
  Variable errno : E -> iProp Σ.
  Variable erange : E.

  Definition error_after before result := if overflow result then erange else before.

  Definition parse_spec which (entry : binding Σ (P * option A * V) Z) : iProp Σ :=
    (□ ∀ p output v s base before,
      ⌜radix v base ∧ valid_base base⌝ -∗ read p s -∗
      (match output with None => emp | Some a => slot a end) -∗ errno before -∗
      run entry (p,output,v) (λ n,
        let result := parse half which base s in
        ⌜n = number result⌝ ∗ read p s ∗
        (match output with None => emp | Some a => written a p (consumed result) end) ∗
        errno (error_after before result)))%I.

  Lemma run_parse which entry p a v s base before :
    radix v base -> valid_base base ->
    parse_spec which entry -∗ read p s -∗ slot a -∗ errno before -∗
    run entry (p, Some a, v) (λ n,
      let result := parse half which base s in
      ⌜n = number result ∧ (consumed result <= length s)%nat⌝ ∗
      read p s ∗ written a p (consumed result) ∗ errno (error_after before result))%I.
  Proof.
    iIntros (Hv Hbase) "#Hapi Hp Ha Herr".
    iPoseProof ("Hapi" $! p (Some a) v s base before with "[] Hp Ha Herr") as "Hcall"; first done.
    iApply (run_wand with "Hcall"). iIntros (n) "(-> & $ & $ & $)".
    iPureIntro. split; [done|apply consumed_bound].
  Qed.
End Numbers.
