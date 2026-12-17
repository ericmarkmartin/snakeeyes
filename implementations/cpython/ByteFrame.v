From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.

Local Open Scope string_scope.

Definition byte_frame_blocks fn (a b l k : loc) :=
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1)
    (val_of_loc <$> [a; b; l; k])) <$> f_code fn.

Section Frame.
  Context `{!refinedcG Σ}.

  (* The second argument is a pointer for copy and compare, an int
     for fill. All three loops keep their parameter slots unchanged. *)
  Lemma wp_byte_frame fn api x y z counter ly p v nv n (Φ : val -> iProp Σ) :
    f_args fn = [(x, void*); (y, ly); (z, it_layout u64)] ->
    f_local_vars fn = [(counter, it_layout u64)] ->
    has_layout_val v ly -> val_to_Z nv u64 = Some n ->
    fntbl_entry api fn -∗
    (∀ a b l k, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b ly⌝ -∗
       ⌜has_layout_loc l (it_layout u64)⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ v -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
       WPs Goto (f_init fn) {{ byte_frame_blocks fn a b l k,
         λ r, a ↦ val_of_loc p ∗ b ↦ v ∗ l ↦ nv ∗ k ↦|it_layout u64| ∗ Φ r }}) -∗
    WP Call (Val api) [Val p; Val v; Val nv] {{ Φ }}.
  Proof.
    iIntros (Hargs Hvar Hv Hn) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; v; nv] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; first apply val_of_loc_n_length.
      constructor; first done. constructor; [exact (val_to_Z_length _ _ _ Hn)|constructor].
    - rewrite /byte_frame_blocks Hargs Hvar. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|l ? lastarg ? Hl Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hsize.
      destruct locals as [|k [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hl & _)". iDestruct "Hlocals" as "[Hk _]".
      iExists (λ r, (a ↦ val_of_loc p ∗ b ↦ v ∗ l ↦ nv ∗ k ↦|it_layout u64| ∗ Φ r)%I).
      iSplitL.
      + by iApply ("Hbody" with "[] [] [] Ha Hb Hl Hk").
      + iIntros (r) "(Ha & Hb & Hl & Hk & Hpost)".
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hl Hn with "Hl") as "Hl".
        iAssert (b ↦|ly|)%I with "[Hb]" as "Hb".
        { iExists v. by iFrame. }
        simpl. by iFrame.
  Qed.
End Frame.
