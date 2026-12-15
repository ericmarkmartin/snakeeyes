From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result DictMerge.
From SnakeEyes.Iris Require Import Contract.

Section Merge.
  Context {Σ : gFunctors} {W O E H F : Type}.
  Variable model : merge_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable replaces : F -> bool -> Prop.
  Local Notation status := (api_result unit E).

  Definition merge_post source replace p q target src w (out : status) : iProp Σ :=
    (receiver p target ∗ receiver q src ∗ ∃ after,
      ⌜merge model target src source replace w out after⌝ ∗
      runtime after (pending_error out))%I.

  Definition generic_merge_spec source (entry : binding Σ (H * H * F) status) : iProp Σ :=
    (□ ∀ p q f target src replace w,
       ⌜valid_target model target w⌝ -∗ ⌜replaces f replace⌝ -∗
       receiver p target -∗ receiver q src -∗ runtime w None -∗
       run entry (p,q,f) (merge_post source replace p q target src w))%I.

  Lemma run_merge_self entry p q f target replace w :
    valid_target model target w -> replaces f replace -> direct model target w = true ->
    generic_merge_spec FromMapping entry -∗
    receiver p target -∗ receiver q target -∗ runtime w None -∗
    run entry (p,q,f) (λ out, ⌜out = Returned tt⌝ ∗
      receiver p target ∗ receiver q target ∗ runtime w None)%I.
  Proof.
    iIntros (Ht Hf Hdirect) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p q f target target replace w
      with "[//] [//] Hp Hq Hw") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (out) "($ & $ & Hpost)".
    iDestruct "Hpost" as (after Hmerge) "Hw".
    destruct (merge_self _ _ _ _ _ _ _ eq_refl Hdirect Hmerge) as [-> ->]. by iFrame.
  Qed.
End Merge.
