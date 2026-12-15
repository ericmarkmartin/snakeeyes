From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result MethodDef ModuleFunctions.
From SnakeEyes.Iris Require Import Contract Effects.

Section Methods.
  Context {Σ : gFunctors} {W O D Fn E H P : Type}.
  Variable m : method_model W O D Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable table : P -> list (method_def Fn) -> iProp Σ.

  Definition spec (entry : binding Σ (H * P) (api_result unit E)) : iProp Σ :=
    (□ ∀ p q x ds w, receiver p x -∗ table q ds -∗ runtime w None -∗
      run_effect runtime entry (p,q) (add_functions m x ds) w
        (λ _ _, receiver p x ∗ table q ds))%I.

  Lemma run_partial entry p q x ds w :
    spec entry -∗ receiver p x -∗ table q ds -∗ runtime w None -∗
    run_effect runtime entry (p,q) (add_functions m x ds) w (λ out after,
      receiver p x ∗ table q ds ∗
      ⌜∀ e, out = Raised e -> failure m x ds w e after⌝)%I.
  Proof.
    iIntros "#Hapi Hp Hq Hw".
    iApply (run_effect_wand with "(Hapi Hp Hq Hw)").
    iIntros (out after Hrun) "[$ $]". iPureIntro.
    intros e ->. by apply partial_install.
  Qed.
End Methods.
