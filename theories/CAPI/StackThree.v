From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary.
Local Open Scope string_scope.

(* Three pointer arguments with an arbitrary stack frame. Only the
   position-specific adapters below need to know the number of locals. *)
Definition three_frame fn x y z (a b c : loc) vars (ls : list loc) :=
  subst_stmt ([(x,val_of_loc a);(y,val_of_loc b);(z,val_of_loc c)] ++
               zip (vars : list (var_name * layout)).*1 (val_of_loc <$> ls)) <$> f_code fn.

Lemma wp_three_frame `{!refinedcG Σ} vars x y z fn client p q r (Φ : val -> iProp Σ) :
  f_args fn = [(x,void*); (y,void*); (z,void*)] -> f_local_vars fn = vars ->
  f_init fn = "#0" -> fntbl_entry client fn -∗
  (∀ a b c ls, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗ ⌜has_layout_loc c void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ c ↦ val_of_loc r -∗
       ([∗ list] l; v ∈ ls; vars, l ↦|v.2|) -∗
       WPs Goto "#0" {{ three_frame fn x y z a b c vars ls, λ v,
         a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ ([∗ list] l; u ∈ ls; vars, l ↦|u.2|) ∗ Φ v }}) -∗
  WP call_three client p (val_of_loc q) r {{ Φ }}.
Proof.
  iIntros (Hargs Hloc Hinit) "Hfn Hbody".
  iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q; val_of_loc r] with "Hfn").
  - apply val_to_of_loc.
  - rewrite Hargs. do 3 (constructor; first apply val_of_loc_n_length). constructor.
  - rewrite Hargs Hloc Hinit. clear Hloc. iNext. iIntros (args ls Hlayout) "Hargs Hlocals".
    inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
    inversion Htail as [|b ? more ? Hb Hmore]; subst.
    inversion Hmore as [|c ? rest ? Hc Hrest]; subst. inversion Hrest; subst. simpl.
    iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
    iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗
      ([∗ list] l; u ∈ ls; vars, l ↦|u.2|) ∗ Φ v)%I).
    iSplitL; first by iApply ("Hbody" with "[] [] [] Ha Hb Hc Hlocals").
    iIntros (v) "(Ha & Hb & Hc & Hl & Hv)". by iFrame.
Qed.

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
  iApply (wp_three_frame _ _ _ _ _ _ _ _ _ _ Hargs Hloc Hinit with "Hfn").
  iIntros (a b c ls Ha Hb Hc) "Ha Hb Hc Hl".
  iDestruct (big_sepL2_length with "Hl") as %Hlen.
  destruct ls as [|? ?]; try discriminate.
  iPoseProof ("Hbody" $! a b c with "[//] [//] [//] Ha Hb Hc") as "Hbody".
  iApply (wps_wand with "Hbody").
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
  iApply (wp_three_frame _ _ _ _ _ _ _ _ _ _ Hargs Hloc Hinit with "Hfn").
  iIntros (a b c ls Ha Hb Hc) "Ha Hb Hc Hl".
  iDestruct (big_sepL2_length with "Hl") as %Hlen.
  destruct ls as [|m [|? ?]]; try discriminate.
  iDestruct "Hl" as "[Hm _]".
  iPoseProof ("Hbody" $! a b c m with "[//] [//] [//] Ha Hb Hc Hm") as "Hbody".
  iApply (wps_wand with "Hbody").
  iIntros (v) "(Ha & Hb & Hc & Hm & Hv)". by iFrame.
Qed.

Definition three_pair_blocks fn x y z fst snd (a b c m n : loc) :=
  subst_stmt [(x,val_of_loc a); (y,val_of_loc b); (z,val_of_loc c); (fst,val_of_loc m); (snd,val_of_loc n)]
    <$> f_code fn.

Lemma wp_three_pair `{!refinedcG Σ} ly ky x y z fst snd fn client p q r (Φ : val -> iProp Σ) :
  f_args fn = [(x,void*); (y,void*); (z,void*)] -> f_local_vars fn = [(fst,ly);(snd,ky)] ->
  f_init fn = "#0" -> fntbl_entry client fn -∗
  (∀ a b c m n, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗ ⌜has_layout_loc c void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ c ↦ val_of_loc r -∗ m ↦|ly| -∗ n ↦|ky| -∗
       WPs Goto "#0" {{ three_pair_blocks fn x y z fst snd a b c m n,
         λ v, a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ m ↦|ly| ∗ n ↦|ky| ∗ Φ v }}) -∗
  WP call_three client p (val_of_loc q) r {{ Φ }}.
Proof.
  iIntros (Hargs Hloc Hinit) "Hfn Hbody".
  iApply (wp_three_frame _ _ _ _ _ _ _ _ _ _ Hargs Hloc Hinit with "Hfn").
  iIntros (a b c ls Ha Hb Hc) "Ha Hb Hc Hl".
  iDestruct (big_sepL2_length with "Hl") as %Hlen.
  destruct ls as [|m [|n [|? ?]]]; try discriminate.
  iDestruct "Hl" as "(Hm & Hn & _)".
  iPoseProof ("Hbody" $! a b c m n with "[//] [//] [//] Ha Hb Hc Hm Hn") as "Hbody".
  iApply (wps_wand with "Hbody").
  iIntros (v) "(Ha & Hb & Hc & Hm & Hn & Hv)". by iFrame.
Qed.
