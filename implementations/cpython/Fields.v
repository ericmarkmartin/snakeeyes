From caesium Require Import proofmode.

Section Fields.
  Context `{!refinedcG Σ}.

  (* The pointer field at a known offset is readable. Fractional ownership
     allows several objects to use the same type structure or method table. *)
  Definition ptr_field (l : loc) (sl : struct_layout) (name : var_name) (p : loc) : iProp Σ :=
    (loc_in_bounds l (ly_size sl) ∗
      ⌜has_layout_loc (l at{sl}ₗ name) void*⌝ ∗
      ∃ q, (l at{sl}ₗ name) ↦{q} val_of_loc p)%I.

  Lemma field_bounds l sl name p :
    ptr_field l sl name p -∗ loc_in_bounds l 0.
  Proof.
    iIntros "[#Hl _]". iApply (loc_in_bounds_shorten with "Hl"). lia.
  Qed.

  (* [p == NULL] is false for an object in an existing allocation. *)
  Lemma wp_test_nonnull p (Φ : val -> iProp Σ) :
    loc_in_bounds p 0 -∗ Φ (i2v 0 i32) -∗
    WP BinOp (EqOp i32) PtrOp PtrOp (Val p) (Val NULL_loc) {{ Φ }}.
  Proof.
    iIntros "#Hp HΦ". iApply (wp_binop_det (i2v 0 i32)). iIntros (σ) "Hσ".
    iDestruct (loc_in_bounds_to_heap_loc_in_bounds with "Hp Hσ") as %Hbounds.
    iApply fupd_mask_intro; first done. iIntros "HE".
    iSplit; last first.
    { iNext. iMod "HE". by iFrame. }
    iPureIntro. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc _ = _). revert select (val_to_loc _ = _).
      rewrite !val_to_of_loc. intros [= <-] [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite (heap_loc_eq_alloc_NULL _ _ Hbounds).
      intros [= <-]. revert select (val_of_Z _ _ _ = _). rewrite val_of_Z_bool. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [apply val_to_of_loc|apply val_to_of_loc|by apply heap_loc_eq_alloc_NULL|done|done].
  Qed.

  (* A read returns a pointer and restores its input resources. *)
  Definition reads_ptr (P : iProp Σ) (e : expr) (p : loc) : iProp Σ :=
    (□ ∀ Φ : val -> iProp Σ, P -∗ (P -∗ Φ (val_of_loc p)) -∗ WP e {{ Φ }})%I.

  Lemma read_local l p :
    has_layout_loc l void* ->
    ⊢ reads_ptr (l ↦ val_of_loc p) (use{PtrOp} (Val l))%E p.
  Proof.
    intros Hl. iIntros "!>" (Φ) "Hl HΦ".
    iApply (wp_deref with "Hl"); [by right|apply val_to_of_loc|exact Hl|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hl". rewrite mem_cast_id_loc. by iApply "HΦ".
  Qed.

  Lemma read_cast P e p :
    reads_ptr P e p -∗ reads_ptr P (UnOp (CastOp PtrOp) PtrOp e) p.
  Proof.
    iIntros "#Hread !>" (Φ) "Hp HΦ". wp_bind.
    iApply ("Hread" with "Hp"). iIntros "Hp".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext. by iApply "HΦ".
  Qed.

  Lemma read_field P e l sl name p :
    is_Some (index_of sl.(sl_members) name) ->
    reads_ptr P e l -∗
    reads_ptr (P ∗ ptr_field l sl name p) (use{PtrOp} (e at{sl} name))%E p.
  Proof.
    intros Hname. iIntros "#Hread !>" (Φ) "[Hp Hf] HΦ". wp_bind.
    iApply ("Hread" with "Hp"). iIntros "Hp".
    iDestruct "Hf" as "(#Hbounds & %Hlayout & Hf)".
    iDestruct "Hf" as (q) "Hf". wp_bind.
    iApply (wp_get_member with "Hbounds"); [apply val_to_of_loc|done|].
    iNext. iApply (wp_deref with "Hf");
      [by right|apply val_to_of_loc|exact Hlayout|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hf". rewrite mem_cast_id_loc.
    iApply ("HΦ" with "[$Hp Hf]"). iFrame "Hbounds". iSplit; first done.
    iExists q. done.
  Qed.

  (* A missing method can have a NULL table or a NULL function field.
     The test [table && table->field] must short-circuit in the first case. *)
  Definition nullable_method (l : loc) (sl : struct_layout) (name : var_name)
      (target : option addr) : iProp Σ :=
    (⌜l = NULL_loc /\ target = None⌝ ∨
      ptr_field l sl name (default NULL_loc (fn_loc <$> target)))%I.

  Lemma wp_method_check P e l sl name target (Φ : val -> iProp Σ) :
    is_Some (index_of sl.(sl_members) name) ->
    reads_ptr P e l -∗ P -∗ nullable_method l sl name target -∗
    (P -∗ nullable_method l sl name target -∗ Φ (i2v (if target is Some _ then 1 else 0) i32)) -∗
    WP LogicalAnd PtrOp PtrOp i32 e (use{PtrOp} (e at{sl} name))%E {{ Φ }}.
  Proof.
    intros Hname. iIntros "#Hread HP Hmethod HΦ". rewrite /LogicalAnd. wp_bind.
    iApply ("Hread" with "HP"). iIntros "HP".
    iDestruct "Hmethod" as "[%Hnull|Hfield]".
    - destruct Hnull as (-> & ->).
      iApply (wp_if_ptr with "[]"); [apply val_to_of_loc|iApply wp_if_precond_null|].
      rewrite bool_decide_false; last by intros H; apply H. iApply @wp_value.
      iApply ("HΦ" with "HP"). by iLeft.
    - iDestruct (field_bounds with "Hfield") as "#Hbounds".
      iDestruct (loc_in_bounds_has_alloc_id with "Hbounds") as %[id Hid].
      iApply (wp_if_ptr with "[]"); [apply val_to_of_loc|by iApply wp_if_precond_alloc|].
      rewrite bool_decide_true; last by intros ->.
      iPoseProof (read_field _ _ _ sl name (default NULL_loc (fn_loc <$> target)) Hname
        with "Hread") as "#Hmethod".
      set check := (use{PtrOp} (e at{sl} name))%E. wp_bind. subst check.
      iApply ("Hmethod" with "[$HP $Hfield]"). iIntros "[HP Hfield]".
      destruct target as [a|]; simpl.
      + iApply (wp_if_ptr with "[]"); [apply val_to_of_loc|by rewrite /wp_if_precond /fn_loc|].
        rewrite bool_decide_true; last by discriminate. iApply @wp_value.
        iApply ("HΦ" with "HP"). by iRight.
      + iApply (wp_if_ptr with "[]"); [apply val_to_of_loc|iApply wp_if_precond_null|].
        rewrite bool_decide_false; last by intros H; apply H. iApply @wp_value.
        iApply ("HΦ" with "HP"). by iRight.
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

End Fields.
