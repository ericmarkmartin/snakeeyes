From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
Local Open Scope string_scope.

Section Pair.
  Context `{!refinedcG Σ}.

  Definition pair_local_blocks fn first second tmp (a b m : loc) :=
    subst_stmt [(first, val_of_loc a); (second, val_of_loc b); (tmp, val_of_loc m)] <$> f_code fn.

  (* Preserve the supplied bytes, including both Caesium encodings of a
     null pointer, when a caller forwards an unchecked object result. *)
  Lemma wp_pair_local_values ly first second tmp fn api (u v : val) (Φ : val -> iProp Σ) :
    f_args fn = [(first, void*); (second, void*)] -> f_local_vars fn = [(tmp, ly)] ->
    f_init fn = "#0" ->
    has_layout_val u void* -> has_layout_val v void* ->
    fntbl_entry api fn -∗
    (∀ a b m, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
       a ↦ u -∗ b ↦ v -∗ m ↦|ly| -∗
       WPs Goto "#0" {{ pair_local_blocks fn first second tmp a b m,
                         λ v, a ↦|void*| ∗ b ↦|void*| ∗ m ↦|ly| ∗ Φ v }}) -∗
    WP Call (Val api) [Val u; Val v] {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit Hu Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [u; v] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; first done. constructor; [done|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Hm _]".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ m ↦|ly| ∗ Φ v)%I). iSplitL.
      + by iApply ("Hbody" with "[] [] Ha Hb Hm").
      + iIntros (result) "(Ha & Hb & Hm & HΦ)". by iFrame.
  Qed.

  Lemma wp_pair_local ly first second tmp fn api p q (Φ : val -> iProp Σ) :
    f_args fn = [(first, void*); (second, void*)] -> f_local_vars fn = [(tmp, ly)] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a b m, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ m ↦|ly| -∗
       WPs Goto "#0" {{ pair_local_blocks fn first second tmp a b m,
                         λ v, a ↦|void*| ∗ b ↦|void*| ∗ m ↦|ly| ∗ Φ v }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    intros Hargs Hlocals Hinit. apply wp_pair_local_values; try done;
      apply val_of_loc_n_length.
  Qed.
End Pair.
