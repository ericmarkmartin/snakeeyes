From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.

Local Open Scope string_scope.

Ltac char_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Character.
  Context `{!refinedcG Σ}.

  (* Both character helpers preserve an integer argument and have one
     local pointer, initialized only on the paths needing it. *)
  Definition scalar_local_post (a m : loc) (arg : val) (Φ : val -> iProp Σ) v :=
    (a ↦ arg ∗ m ↦|void*| ∗ Φ v)%I.

  Lemma wp_scalar_local it name tmp fn api v n Φ :
    f_args fn = [(name, it_layout it)] -> f_local_vars fn = [(tmp, void*)] ->
    f_init fn = "#0" -> val_to_Z v it = Some n ->
    fntbl_entry api fn -∗
    (∀ a m, ⌜has_layout_loc a (it_layout it)⌝ -∗ a ↦ v -∗ m ↦|void*| -∗
      WPs Goto "#0" {{ local_blocks fn name tmp a m, scalar_local_post a m v Φ }}) -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Harg Hlocal Hinit Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [v] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Harg. constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - rewrite Harg Hlocal Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? more ? Ha Hmore]; subst. inversion Hmore; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Hm _]".
      iExists (scalar_local_post a m v Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Hm").
      + iIntros (r) "(Ha & Hm & HΦ)".
        iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wps_return_local_pointer blocks a v m p Φ :
    has_layout_loc m void* ->
    a ↦ v -∗ m ↦ val_of_loc p -∗ Φ (val_of_loc p) -∗
    WPs Return (use{PtrOp} (Val m)) {{ blocks, scalar_local_post a m v Φ }}.
  Proof.
    iIntros (Hm) "Ha Hm HΦ". wps_bind.
    iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm". by iFrame.
  Qed.
End Character.
