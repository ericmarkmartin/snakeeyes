From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.

Local Open Scope string_scope.

Section Stack.
  Context `{!refinedcG Σ}.

  Definition local_blocks fn arg tmp (a m : loc) :=
    subst_stmt [(arg, val_of_loc a); (tmp, val_of_loc m)] <$> f_code fn.

  Definition local_post a m (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ m ↦|void*| ∗ Φ v)%I.

  Definition frame_post ly a m (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ m ↦|ly| ∗ Φ v)%I.

  Lemma wp_one_local_layout ly arg tmp fn api p Φ :
    f_args fn = [(arg, void*)] -> f_local_vars fn = [(tmp, ly)] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a m, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗ m ↦|ly| -∗
       WPs Goto "#0" {{ local_blocks fn arg tmp a m, frame_post ly a m Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Hm _]".
      iExists (frame_post ly a m Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Hm").
      + iIntros (v) "(Ha & Hm & HΦ)". by iFrame.
  Qed.

  Lemma wp_one_local arg tmp fn api p Φ :
    f_args fn = [(arg, void*)] -> f_local_vars fn = [(tmp, void*)] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a m, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗ m ↦|void*| -∗
       WPs Goto "#0" {{ local_blocks fn arg tmp a m, local_post a m Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof. apply (wp_one_local_layout (void*)). Qed.

  (* One pointer argument, an arbitrary control-flow graph and no locals. *)
  Definition pointer_blocks fn arg (a : loc) :=
    subst_stmt [(arg, val_of_loc a)] <$> f_code fn.

  Lemma wp_pointer_blocks arg fn api p (Φ : val -> iProp Σ) :
    f_args fn = [(arg, void*)] -> f_local_vars fn = [] -> f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗
       WPs Goto "#0" {{ pointer_blocks fn arg a, λ v, a ↦|void*| ∗ Φ v }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->. simpl.
      iDestruct "Hargs" as "[Ha _]". iExists (λ v, (a ↦|void*| ∗ Φ v)%I).
      iSplitL; first by iApply ("Hbody" with "[] Ha").
      iIntros (v) "[Ha HΦ]". by iFrame.
  Qed.

  Lemma wp_ptr_local a p (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    (a ↦ val_of_loc p -∗ Φ (val_of_loc p)) -∗
    WP (use{PtrOp} (Val a))%E {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha HΦ".
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. by iApply "HΦ".
  Qed.

  Lemma wp_call_pointer api a p (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    (a ↦ val_of_loc p -∗ WP call_ptr api p {{ Φ }}) -∗
    WP Call (Val api) [@{expr} use{PtrOp} (Val a)] {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha Hcall". iApply wp_call_bind. iApply @wp_value. simpl.
    by iApply (wp_ptr_local with "Ha Hcall").
  Qed.

  Lemma forget_pointer a p :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ a ↦|void*|.
  Proof.
    iIntros (Ha) "Ha". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.

  Lemma wps_store Q Φ l ot v s :
    has_layout_val v (ot_layout ot) ->
    l ↦|ot_layout ot| -∗
    (⌜has_layout_loc l (ot_layout ot)⌝ -∗ l ↦ v -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val l <-{ot} Val v; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hv) "Hl Hs". iDestruct (heap_mapsto_layout_has_layout with "Hl") as %Hl.
    iApply wps_assign; [by right|apply val_to_of_loc|].
    iModIntro. iSplit; first done. iFrame "Hl".
    iNext. iIntros "Hl !>". by iApply ("Hs" with "[] Hl").
  Qed.

  Lemma wp_int_local a it v n (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout it) -> val_to_Z v it = Some n ->
    a ↦ v -∗ (a ↦ v -∗ Φ v) -∗ WP (use{IntOp it} (Val a))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha HΦ".
    iApply (wp_deref with "Ha");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Ha". rewrite (mem_cast_id_int _ _ _ Hv). by iApply "HΦ".
  Qed.

  Lemma forget_int a it v n :
    has_layout_loc a (it_layout it) -> val_to_Z v it = Some n ->
    a ↦ v -∗ a ↦|it_layout it|.
  Proof.
    iIntros (Ha Hv) "Ha". have Hlength := val_to_Z_length _ _ _ Hv. iExists v. by iFrame.
  Qed.
End Stack.
