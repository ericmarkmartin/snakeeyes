From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ImportMetadata.
From SnakeEyes.Iris Require Import Contract Effects.

Section Metadata.
  Context {Σ : gFunctors} {W O E P : Type}.
  Variable m : import_data W O E.
  Variable maximum : Z.
  Variable runtime : W -> option E -> iProp Σ.

  Definition number_spec (entry : binding Σ unit (api_result Z E)) : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      run_effect runtime entry tt (magic_number m maximum) w (λ _ _, emp))%I.

  Lemma run_number entry w n :
    stable_magic m maximum w n ->
    number_spec entry -∗ runtime w None -∗
    run entry tt (λ out, ⌜out = Returned n⌝ ∗ runtime w None)%I.
  Proof.
    iIntros (Hstable) "#Hapi Hw". iApply (run_wand with "(Hapi Hw)").
    iIntros (out) "H". iDestruct "H" as (after Hout) "[_ Hw]".
    destruct (known_magic _ _ _ _ _ _ Hstable Hout) as [-> ->]. by iFrame.
  Qed.

  Variable tag : text.
  Variable address : P.
  Variable static : P -> text -> iProp Σ.

  Definition tag_spec (entry : binding Σ unit P) : iProp Σ :=
    (□ run entry tt (λ p, ⌜p = address⌝ ∗ static p tag))%I.

  Lemma run_tag_twice entry :
    tag_spec entry -∗ run entry tt (λ p, static p tag ∗
      run entry tt (λ q, ⌜p = q⌝ ∗ static q tag))%I.
  Proof.
    iIntros "#Hapi". iApply (run_wand with "Hapi"). iIntros (p) "[-> $]".
    iApply (run_wand with "Hapi"). iIntros (q) "[-> $]". done.
  Qed.
End Metadata.
