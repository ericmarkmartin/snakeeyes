From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text SysArgv.
From SnakeEyes.Iris Require Import Contract.

Section Arguments.
  Context {Σ : gFunctors} {W O E V S : Type}.
  Variable m : argv_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable integer : V -> Z -> Prop.
  Variable storage : S -> Z -> list text -> iProp Σ.

  Definition post which p n input w : iProp Σ :=
    (storage p n input ∗ ∃ after, ⌜set_argv m which input w (Returned tt) after⌝ ∗
      runtime after None)%I.

  Definition default_spec (entry : binding Σ (V * S) unit) : iProp Σ :=
    (□ ∀ v p n input w, ⌜integer v n ∧ returning m Default input w⌝ -∗
      storage p n input -∗ runtime w None -∗ run entry (v,p) (λ _, post Default p n input w))%I.

  Definition explicit_spec (entry : binding Σ (V * S * V) unit) : iProp Σ :=
    (□ ∀ v p flag n k input w,
      ⌜integer v n ∧ integer flag k ∧ returning m (Explicit (negb (k =? 0)%Z)) input w⌝ -∗
      storage p n input -∗ runtime w None -∗
      run entry (v,p,flag) (λ _, post (Explicit (negb (k =? 0)%Z)) p n input w))%I.

  Lemma run_isolated entry v p n input w :
    isolated m w = true -> integer v n -> returning m Default input w ->
    default_spec entry -∗ storage p n input -∗ runtime w None -∗
    run entry (v,p) (λ _, post (Explicit false) p n input w).
  Proof.
    iIntros (Hisolated Hv Hsafe) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! v p n input w with "[] Hp Hw") as "H"; first done.
    by rewrite /post (isolated_call _ _ _ Hisolated) no_path.
  Qed.

  Lemma run_reset entry zero null w :
    integer zero 0 -> returning m (Explicit false) [] w ->
    explicit_spec entry -∗ storage null 0 [] -∗ runtime w None -∗
    run entry (zero,null,zero) (λ _, ∃ after,
      ⌜install m [] w (Returned tt) after⌝ ∗ runtime after None)%I.
  Proof.
    iIntros (Hzero Hsafe) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! zero null zero 0 0 [] w with "[] Hp Hw") as "H"; first done.
    iApply (run_wand with "H"). by iIntros (u) "[_ $]".
  Qed.
End Arguments.
