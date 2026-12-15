From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary.
Local Open Scope string_scope.

(* Three pointer arguments with arbitrary names and control flow. *)
Definition three_blocks fn x y z (a b c : loc) :=
  subst_stmt [(x,val_of_loc a); (y,val_of_loc b); (z,val_of_loc c)] <$> f_code fn.

Lemma wp_three_pointers `{!refinedcG Σ} x y z fn client p q r (Φ : val -> iProp Σ) :
  f_args fn = [(x,void*); (y,void*); (z,void*)] -> f_local_vars fn = [] ->
  f_init fn = "#0" -> fntbl_entry client fn -∗
  (∀ a b c, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗ ⌜has_layout_loc c void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ c ↦ val_of_loc r -∗
       WPs Goto "#0"
       {{ three_blocks fn x y z a b c, λ v, a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ v }}) -∗
  WP call_three client p (val_of_loc q) r {{ Φ }}.
Proof.
  iIntros (Hargs Hloc Hinit) "Hfn Hbody".
  iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q; val_of_loc r] with "Hfn").
  - apply val_to_of_loc.
  - rewrite Hargs. do 3 (constructor; first apply val_of_loc_n_length). constructor.
  - rewrite Hargs Hloc Hinit. iNext. iIntros (args local Hlayout) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
    inversion Htail as [|b ? more ? Hb Hmore]; subst.
    inversion Hmore as [|c ? rest ? Hc Hrest]; subst. inversion Hrest; subst. simpl.
    iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
    iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ v)%I).
    iSplitL; first by iApply ("Hbody" with "[] [] [] Ha Hb Hc").
    iIntros (v) "(Ha & Hb & Hc & Hv)". by iFrame.
Qed.

Definition three_local_blocks fn x y z tmp (a b c m : loc) :=
  subst_stmt [(x,val_of_loc a); (y,val_of_loc b); (z,val_of_loc c); (tmp,val_of_loc m)]
    <$> f_code fn.

Lemma wp_three_local `{!refinedcG Σ} ly x y z tmp fn client p q r (Φ : val -> iProp Σ) :
  f_args fn = [(x,void*); (y,void*); (z,void*)] -> f_local_vars fn = [(tmp,ly)] ->
  f_init fn = "#0" -> fntbl_entry client fn -∗
  (∀ a b c m, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗ ⌜has_layout_loc c void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ c ↦ val_of_loc r -∗ m ↦|ly| -∗
       WPs Goto "#0" {{ three_local_blocks fn x y z tmp a b c m,
         λ v, a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ m ↦|ly| ∗ Φ v }}) -∗
  WP call_three client p (val_of_loc q) r {{ Φ }}.
Proof.
  iIntros (Hargs Hloc Hinit) "Hfn Hbody".
  iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q; val_of_loc r] with "Hfn").
  - apply val_to_of_loc.
  - rewrite Hargs. do 3 (constructor; first apply val_of_loc_n_length). constructor.
  - rewrite Hargs Hloc Hinit. iNext. iIntros (args local Hlayout) "Hargs Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct local as [|m [|? ?]]; try discriminate.
    inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
    inversion Htail as [|b ? more ? Hb Hmore]; subst.
    inversion Hmore as [|c ? rest ? Hc Hrest]; subst. inversion Hrest; subst. simpl.
    iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "[Hm _]".
    iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ m ↦|ly| ∗ Φ v)%I).
    iSplitL; first by iApply ("Hbody" with "[] [] [] Ha Hb Hc Hm").
    iIntros (v) "(Ha & Hb & Hc & Hm & Hv)". by iFrame.
Qed.
