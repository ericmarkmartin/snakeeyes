From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Slices.
From SnakeEyes.CAPI Require Import Slices.

Section DeleteOne.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : slice_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* The caller reaches this operation only on a strong read hit.
     Replacement is NULL, and [i, i+1) contains exactly the item read.
     The caller frames its temporary reference across the operation. *)
  Definition delete_one (api : loc) : iProp Σ :=
    (□ ∀ p iv j x items i y w, ⌜val_to_Z iv ssize_t = Some i⌝ -∗
      ⌜val_to_Z j ssize_t = Some (i+1)%Z⌝ -∗
      ⌜contents (arrays model) ListPayload w x = Some items⌝ -∗
      ⌜at_index items i = Some y⌝ -∗ receiver p x -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_set_args p iv j NULL_loc)
        {{ splice_post model runtime receiver true p x i (i+1)%Z None w }})%I.

  Lemma delete_from_slice api :
    slice_set_spec model runtime receiver true api -∗ delete_one api.
  Proof.
    iIntros "#Hsplice !>" (p iv j x items i y w Hi Hj Hitems _) "Hp Hw".
    iPoseProof ("Hsplice" $! p iv j NULL_loc x i (i+1)%Z None w
      with "[//] [//] [] Hp [] Hw") as "H"; [by iPureIntro; intros _; exists items|done|].
    iApply (wp_wand with "H"). by iIntros (v) "[_ $]".
  Qed.
End DeleteOne.
