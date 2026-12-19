From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import NamedLocals.

Local Open Scope list_scope.

Definition named_sized_blocks fn x y z (a b c : loc) (f : var_name -> loc) :=
  subst_stmt ((x, val_of_loc a) :: (y, val_of_loc b) :: (z, val_of_loc c) ::
    (local_binding f <$> (f_local_vars fn).*1)) <$> f_code fn.

Section Locals.
  Context `{!refinedcG Σ}.

  Lemma wp_named_sized fn x y z ly api p q i (Φ : val -> iProp Σ) :
    f_args fn = [(x, void*); (y, void*); (z, ly)] -> NoDup (f_local_vars fn).*1 ->
    length i = ly_size ly ->
    fntbl_entry api fn -∗
    (∀ a b c f, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      ⌜has_layout_loc c ly⌝ -∗ a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗
      c ↦ i -∗ named_cells f (f_local_vars fn) -∗
      WPs Goto (f_init fn) {{ named_sized_blocks fn x y z a b c f,
        λ v, a ↦|void*| ∗ b ↦|void*| ∗ c ↦|ly| ∗ named_cells f (f_local_vars fn) ∗ Φ v }}) -∗
    WP sized_expr api (p,q,i) {{ Φ }}.
  Proof.
    iIntros (Hargs Hdup Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q; i] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. do 2 (constructor; first apply val_of_loc_n_length). constructor; [done|constructor].
    - rewrite Hargs. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? last ? Hc Hlast]; subst. inversion Hlast; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      have [f ->] := bind_locals _ locals Hdup ltac:(by rewrite length_fmap).
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iEval (rewrite named_cells_order) in "Hlocals".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|ly| ∗
        named_cells f (f_local_vars fn) ∗ Φ v)%I).
      iSplitL.
      + simpl. rewrite binding_zip. by iApply ("Hbody" with "[] [] [] Ha Hb Hc Hlocals").
      + iIntros (v) "(Ha & Hb & Hc & Hlocals & Hpost)".
        rewrite named_cells_order. simpl. by iFrame.
  Qed.
End Locals.
