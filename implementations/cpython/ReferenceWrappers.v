From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields ReferenceCode.

Local Open Scope string_scope.

(* Nullable reference operations also accept Caesium's alternative
   representation of the null pointer as a sequence of zero bytes. Keep
   the original value through loads, pointer casts and the return path. *)
Definition reference_blocks fn name (a : loc) :=
  subst_stmt [(name, val_of_loc a)] <$> f_code fn.

Section Wrappers.
  Context `{!refinedcG Σ}.

  Lemma wp_reference_frame fn api name v p (Φ : val -> iProp Σ) :
    f_args fn = [(name, void*)] -> f_local_vars fn = [] -> f_init fn = "#0" ->
    val_to_loc v = Some p ->
    fntbl_entry api fn -∗
    (∀ a, ⌜has_layout_loc a void*⌝ -∗ a ↦ v -∗
      WPs Goto "#0" {{ reference_blocks fn name a, λ r, a ↦|void*| ∗ Φ r }}) -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [v] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [exact (val_to_loc_length v (ex_intro _ _ Hv))|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ r, (a ↦|void*| ∗ Φ r)%I). iSplitL.
      + by iApply ("Hbody" with "[] Ha").
      + iIntros (r) "[Ha HΦ]". by iFrame.
  Qed.

  Lemma wp_reference_load a v p (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> val_to_loc v = Some p ->
    a ↦ v -∗ (a ↦ v -∗ Φ v) -∗ WP (use{PtrOp} (Val a))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha HΦ". iApply (wp_deref with "Ha");
      [by right|apply val_to_of_loc|done|exact (val_to_loc_length v (ex_intro _ _ Hv))|].
    iNext. iIntros (st) "Ha". rewrite /mem_cast Hv /=. by iApply "HΦ".
  Qed.

  Lemma forget_reference a v p :
    has_layout_loc a void* -> val_to_loc v = Some p -> a ↦ v -∗ a ↦|void*|.
  Proof.
    iIntros (Ha Hv) "Ha". iExists v. iFrame.
    iPureIntro. split; [exact (val_to_loc_length v (ex_intro _ _ Hv))|done].
  Qed.

  Lemma wp_reference_test v p (Φ : val -> iProp Σ) :
    val_to_loc v = Some p ->
    wp_if_precond p -∗
    Φ (i2v (bool_to_Z (bool_decide (p <> NULL_loc))) i32) -∗
    WP BinOp (NeOp i32) PtrOp PtrOp (Val v) (Val NULL_loc) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hp HΦ".
    iApply (wp_binop_det (i2v (bool_to_Z (bool_decide (p <> NULL_loc))) i32)).
    iIntros (σ) "Hσ".
    iDestruct (wp_if_precond_heap_loc_eq with "Hp Hσ") as %Heq.
    iApply fupd_mask_intro; first done. iIntros "HE".
    iSplit; last first. { iNext. iMod "HE". by iFrame. }
    iPureIntro. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc (val_of_loc NULL_loc) = _).
      rewrite val_to_of_loc. intros [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite Heq. intros [= <-].
      revert select (val_of_Z _ _ _ = _).
      rewrite val_of_Z_bool negb_bool_decide_eq. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [exact Hv|apply val_to_of_loc|exact Heq| |apply val_of_Z_bool].
      by rewrite negb_bool_decide_eq.
  Qed.

  Local Ltac reference_jump :=
    iApply wps_goto; [by rewrite /reference_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  Local Lemma wps_reference_call a v p (target : loc) s blocks Φ :
    has_layout_loc a void* -> val_to_loc v = Some p ->
    a ↦ v -∗ (a ↦ v -∗ WP Call (Val target) [Val v] {{ _, WPs s {{ blocks, Φ }} }}) -∗
    WPs (expr: Call (Val target) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))]; s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha Hcall". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    wp_bind. iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_cast_loc _ _ p); first done. iNext.
    iApply (wp_wand with "(Hcall Ha)"). iIntros (r) "Hs".
    iApply wps_exprs. iApply step_fupd_intro => //.
  Qed.

  (* Py_XINCREF only calls the non-null action when the test succeeds.
     The same generated control flow is used for Py_XDECREF. *)
  Lemma wp_nullable_reference api target v p (Φ : val -> iProp Σ) :
    val_to_loc v = Some p ->
    fntbl_entry api (impl_Py_XINCREF target) -∗ wp_if_precond p -∗
    (if decide (p = NULL_loc) then Φ VOID else
      WP Call (Val target) [Val v] {{ _, Φ VOID }}) -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hp Hnext".
    iApply (wp_reference_frame _ _ "op" _ p with "Hfn"); try done.
    iIntros (a Ha) "Ha". reference_jump. wps_bind. wp_bind.
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_reference_test _ _ _ Hv with "Hp").
    iApply wps_if; first apply i2v_bool_Some. destruct (decide (p = NULL_loc)) as [->|Hne].
    - rewrite (bool_decide_false (NULL_loc <> NULL_loc)); last by intros H; apply H. reference_jump.
      iApply wps_return. iFrame "Hnext". by iApply (forget_reference _ _ _ Ha Hv with "Ha").
    - rewrite (bool_decide_true (p <> NULL_loc)); last done. reference_jump.
      iApply (wps_reference_call _ _ _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hnext"). iIntros (r) "HΦ". iApply wps_return.
      iFrame "HΦ". by iApply (forget_reference _ _ _ Ha Hv with "Ha").
  Qed.

  Lemma wp_reference_void api target v p (Φ : val -> iProp Σ) :
    val_to_loc v = Some p ->
    fntbl_entry api (impl_Py_IncRef target) -∗
    WP Call (Val target) [Val v] {{ _, Φ VOID }} -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hcall".
    iApply (wp_reference_frame _ _ "o" _ p with "Hfn"); try done.
    iIntros (a Ha) "Ha". reference_jump.
    iApply (wps_reference_call _ _ _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "HΦ". iApply wps_return.
    iFrame "HΦ". by iApply (forget_reference _ _ _ Ha Hv with "Ha").
  Qed.

  Lemma wp_reference_inline api target v p (Φ : val -> iProp Σ) :
    val_to_loc v = Some p ->
    fntbl_entry api (impl__Py_NewRef target) -∗
    WP Call (Val target) [Val v] {{ _, Φ v }} -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hcall".
    iApply (wp_reference_frame _ _ "obj" _ p with "Hfn"); try done.
    iIntros (a Ha) "Ha". reference_jump.
    iApply (wps_reference_call _ _ _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "HΦ". wps_bind.
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha". iApply wps_return.
    iFrame "HΦ". by iApply (forget_reference _ _ _ Ha Hv with "Ha").
  Qed.

  Lemma wp_reference_export api target v p (Φ : val -> iProp Σ) :
    val_to_loc v = Some p ->
    fntbl_entry api (impl_Py_NewRef target) -∗
    WP Call (Val target) [Val v] {{ Φ }} -∗ WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hcall".
    iApply (wp_reference_frame _ _ "obj" _ p with "Hfn"); try done.
    iIntros (a Ha) "Ha". reference_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "HΦ". iApply wps_return.
    iFrame "HΦ". by iApply (forget_reference _ _ _ Ha Hv with "Ha").
  Qed.
End Wrappers.
