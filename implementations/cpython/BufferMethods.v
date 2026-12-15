From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe BufferCode.

Local Open Scope string_scope.

Lemma buffer_layouts :
  ly_size struct__object = 16%nat /\ ly_size struct__typeobject = 416%nat /\
  ly_size struct_buffer = 16%nat /\
  offset_of (sl_members struct__typeobject) "tp_name" = Some 24%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_buffer" = Some 160%nat /\
  offset_of (sl_members struct_buffer) "bf_getbuffer" = Some 0%nat /\
  offset_of (sl_members struct_buffer) "bf_releasebuffer" = Some 8%nat.
Proof. done. Qed.

Definition missing_method sl name e :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (BinOp (EqOp i32) PtrOp PtrOp e (Val NULL_loc))
    (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (e at{sl} name))%E (Val NULL_loc)).

Section Methods.
  Context `{!refinedcG Σ}.

  Lemma wp_pointer_null p (Φ : val -> iProp Σ) :
    wp_if_precond p -∗ Φ (i2v (bool_to_Z (bool_decide (p = NULL_loc))) i32) -∗
    WP BinOp (EqOp i32) PtrOp PtrOp (Val p) (Val NULL_loc) {{ Φ }}.
  Proof.
    iIntros "Hp HΦ".
    iApply (wp_binop_det (i2v (bool_to_Z (bool_decide (p = NULL_loc))) i32)).
    iIntros (σ) "Hσ".
    iDestruct (wp_if_precond_heap_loc_eq with "Hp Hσ") as %Heq.
    iApply fupd_mask_intro; first done. iIntros "HE".
    iSplit; last first. { iNext. iMod "HE". by iFrame. }
    iPureIntro. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc _ = _). revert select (val_to_loc _ = _).
      rewrite !val_to_of_loc. intros [= <-] [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite Heq. intros [= <-].
      revert select (val_of_Z _ _ _ = _). rewrite val_of_Z_bool. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [apply val_to_of_loc|apply val_to_of_loc|exact Heq|done|apply val_of_Z_bool].
  Qed.

  Lemma wp_missing_method P e l sl name target (Φ : val -> iProp Σ) :
    is_Some (index_of sl.(sl_members) name) ->
    reads_ptr P e l -∗ P -∗ nullable_method l sl name target -∗
    (P -∗ nullable_method l sl name target -∗ Φ (i2v (if target is Some _ then 0 else 1) i32)) -∗
    WP missing_method sl name e {{ Φ }}.
  Proof.
    intros Hname. iIntros "#Hread HP Hmethod HΦ". rewrite /missing_method /LogicalOr.
    wp_bind. iApply ("Hread" with "HP"). iIntros "HP". wp_bind.
    iDestruct "Hmethod" as "[%Hnull|Hfield]".
    - destruct Hnull as (-> & ->).
      iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      iApply ("HΦ" with "HP"). by iLeft.
    - iDestruct (field_bounds with "Hfield") as "#Hbounds".
      iApply (wp_test_nonnull with "Hbounds").
      iApply (wp_if_int _ _ _ _ _ 0); first done.
      iPoseProof (read_field _ _ _ sl name (pointer target) Hname with "Hread") as "#Hmethod".
      set check := (use{PtrOp} (e at{sl} name))%E. wp_bind. subst check.
      iApply ("Hmethod" with "[$HP $Hfield]"). iIntros "[HP Hfield]". wp_bind.
      destruct target as [a|].
      + iApply (wp_pointer_null with "[]"); first by rewrite /pointer /wp_if_precond /fn_loc.
        rewrite (bool_decide_false (pointer (Some a) = NULL_loc)); last by discriminate.
        iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
        iApply ("HΦ" with "HP"). by iRight.
      + iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
        rewrite (bool_decide_true (pointer None = NULL_loc)); last done.
        iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
        iApply ("HΦ" with "HP"). by iRight.
  Qed.

  Definition buffer_entry h t table name target : iProp Σ :=
    (object_type h t ∗ ptr_field t struct__typeobject "tp_as_buffer" table ∗
      nullable_method table struct_buffer name target)%I.

  (* The dispatcher borrows fields through selection and the second
     slot read, returning them before entering an unknown callback. *)
  Definition buffer_loan h name target (R : iProp Σ) : iProp Σ :=
    (∃ t table, buffer_entry h t table name target ∗
      (buffer_entry h t table name target -∗ R))%I.

  Lemma owner_bounds h name target R :
    buffer_loan h name target R -∗ loc_in_bounds h 0.
  Proof.
    iIntros "H". iDestruct "H" as (t table) "[[Hobj _] _]".
    by iApply (field_bounds with "Hobj").
  Qed.

  Lemma wps_buffer_table blocks Φ a m h type_api name target R s :
    has_layout_loc a void* ->
    fntbl_entry type_api impl_Py_TYPE -∗
    a ↦ val_of_loc h -∗ m ↦|void*| -∗ buffer_loan h name target R -∗
    (∀ table, ⌜has_layout_loc m void*⌝ -∗ a ↦ val_of_loc h -∗ m ↦ val_of_loc table -∗
      nullable_method table struct_buffer name target -∗
      (nullable_method table struct_buffer name target -∗ R) -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (Val m <-{PtrOp} use{PtrOp} ((receiver_type type_api a) at{struct__typeobject} "tp_as_buffer");
      s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "#Htype Ha Hm Hloan Hnext".
    iDestruct "Hloan" as (t table) "[(Hobj & Htable & Hslot) Hclose]".
    iPoseProof (read_receiver_type _ _ h t Ha with "Htype") as "#Hget".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_as_buffer" table
      ltac:(by eexists) with "Hget") as "#Hread".
    wps_bind. iApply ("Hread" with "[$Ha $Hobj $Htable]"). iIntros "[[Ha Hobj] Htable]".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". iApply ("Hnext" with "[] Ha Hm Hslot"); first done.
    iIntros "Hslot". by iApply ("Hclose" with "[$Hobj $Htable $Hslot]").
  Qed.

  Lemma read_buffer_slot m table name callee :
    is_Some (index_of struct_buffer.(sl_members) name) -> has_layout_loc m void* ->
    ⊢ reads_ptr (m ↦ val_of_loc table ∗ nullable_method table struct_buffer name (Some callee))
        (use{PtrOp} ((use{PtrOp} (Val m)) at{struct_buffer} name))%E (fn_loc callee).
  Proof.
    intros Hname Hm. iPoseProof (read_local m table Hm) as "#Htable".
    iPoseProof (read_field _ _ _ struct_buffer name (fn_loc callee) Hname with "Htable") as "#Hread".
    iIntros "!>" (Φ) "[Hm Hslot] HΦ". iDestruct "Hslot" as "[%Hnull|Hfield]"; first naive_solver.
    iApply ("Hread" with "[$Hm $Hfield]"). iIntros "[Hm Hfield]".
    iApply ("HΦ" with "[$Hm Hfield]"). by iRight.
  Qed.
End Methods.
