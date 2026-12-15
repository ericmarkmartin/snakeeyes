From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Stack Branch Ssize BufferLayout.
From SnakeEyes.CPython Require Import Probe TruthOps GeometryCode BufferColumns BufferFields
  ContiguousOrder.

Local Open Scope string_scope.

Definition select_order (a : loc) code :=
  (BinOp (EqOp i32) (IntOp i32) (IntOp i32)
    (UnOp (CastOp (IntOp i32)) (IntOp u8) (use{IntOp u8} (Val a)))
    (i2v code i32))%E.

Definition dispatch_blocks c f a b :=
  subst_stmt [("view", val_of_loc a); ("order", val_of_loc b)] <$>
    f_code (impl_PyBuffer_IsContiguous c f).

Ltac dispatch_jump :=
  iApply wps_goto;
    [rewrite /dispatch_blocks lookup_fmap;
     cbn [impl_PyBuffer_IsContiguous f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition dispatch_post a b p base g ok v : iProp Σ :=
    (a ↦|void*| ∗ b ↦|it_layout u8| ∗ ⌜val_to_Z v i32 = Some (bool_to_Z ok)⌝ ∗
     geometry_fields p base g)%I.

  Lemma read_order_code b tag order code :
    has_layout_loc b (it_layout u8) -> order_value tag order ->
    val_to_Z (i2v code i32) i32 = Some code ->
    ⊢ reads_flag (b ↦ tag) (select_order b code) (Z.eqb order code).
  Proof.
    iIntros (Hb [Hv Hrange] Hcode) "!>". iIntros (Φ) "Hb HΦ".
    rewrite /select_order. iApply wp_left_operand. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply (wp_integer_cast _ _ order); [done| |].
    { change (-(2^31) <= order <= 2^31 - 1)%Z. lia. }
    iIntros (w Hw). iApply (wp_int_eq _ _ _ order code); [done|done|]. iNext.
    have Heq : bool_decide (order = code) = Z.eqb order code.
    { case_bool_decide; symmetry; [by apply Z.eqb_eq|by apply Z.eqb_neq]. }
    rewrite Heq. iApply ("HΦ" with "[] Hb"). by rewrite i2v_bool_Some.
  Qed.

  Lemma dispatch_return blocks a b tag order p base g v ok :
    has_layout_loc a void* -> has_layout_loc b (it_layout u8) -> order_value tag order ->
    val_to_Z v i32 = Some (bool_to_Z ok) ->
    a ↦ val_of_loc p -∗ b ↦ tag -∗ geometry_fields p base g -∗
    WPs Return (Val v) {{ blocks, dispatch_post a b p base g ok }}.
  Proof.
    iIntros (Ha Hb [Htag _] Hv) "Ha Hb Hview". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Htag with "Hb") as "Hb". by iFrame.
  Qed.

  Lemma wps_dispatch c f a b tag order p base g :
    has_layout_loc a void* -> has_layout_loc b (it_layout u8) -> order_value tag order ->
    valid_geometry g ->
    fntbl_entry c impl__IsCContiguous -∗ fntbl_entry f impl__IsFortranContiguous -∗
    a ↦ val_of_loc p -∗ b ↦ tag -∗ geometry_fields p base g -∗
    WPs Goto "#0" {{ dispatch_blocks c f a b, dispatch_post a b p base g (contiguous order g) }}.
  Proof.
    iIntros (Ha Hb Htag Hg) "#Hc #Hf Ha Hb Hview".
    iDestruct (view_bounds with "Hview") as "#Hp".
    iDestruct (view_columns p base g Hg) as "(_ & _ & #Hsub)".
    iPoseProof (read_column_test true _ _ _ "suboffsets" _ _ _ ltac:(by eexists) Ha
      with "Hp Hsub") as "#Htest".
    dispatch_jump. wps_bind. iApply ("Htest" with "[$Ha $Hview]").
    iIntros (v Hv) "[Ha Hview]". iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    rewrite /contiguous. destruct (suboffsets g).
    { dispatch_jump. by iApply (dispatch_return _ _ _ _ _ _ _ _ _ false Ha Hb Htag
        with "Ha Hb Hview"). }
    iPoseProof (read_contiguous_order false c a p base g Ha Hg with "Hc") as "#HC".
    iPoseProof (read_contiguous_order true f a p base g Ha Hg with "Hf") as "#HF".
    dispatch_jump. dispatch_jump. wps_bind.
    iApply (read_order_code _ _ _ c_order Hb Htag ltac:(done) with "Hb").
    iIntros (x Hx) "Hb". iApply (wps_if _ _ _ _ _ _ _ _ Hx). destruct (Z.eqb order c_order).
    { dispatch_jump. wps_bind. iApply ("HC" with "[$Ha $Hview]"). iIntros (r Hr) "[Ha Hview]".
      by iApply (dispatch_return _ _ _ _ _ _ _ _ _ _ Ha Hb Htag Hr with "Ha Hb Hview"). }
    dispatch_jump. wps_bind.
    iApply (read_order_code _ _ _ f_order Hb Htag ltac:(done) with "Hb").
    iIntros (y Hy) "Hb". iApply (wps_if _ _ _ _ _ _ _ _ Hy). destruct (Z.eqb order f_order).
    { dispatch_jump. wps_bind. iApply ("HF" with "[$Ha $Hview]"). iIntros (r Hr) "[Ha Hview]".
      by iApply (dispatch_return _ _ _ _ _ _ _ _ _ _ Ha Hb Htag Hr with "Ha Hb Hview"). }
    dispatch_jump. wps_bind.
    iApply (read_order_code _ _ _ any_order Hb Htag ltac:(done) with "Hb").
    iIntros (z Hz) "Hb". iApply (wps_if _ _ _ _ _ _ _ _ Hz). destruct (Z.eqb order any_order).
    - dispatch_jump. wps_bind. iPoseProof (flag_or with "HC HF") as "#HA".
      iApply ("HA" with "[$Ha $Hview]"). iIntros (r Hr) "[Ha Hview]".
      by iApply (dispatch_return _ _ _ _ _ _ _ _ _ _ Ha Hb Htag Hr with "Ha Hb Hview").
    - dispatch_jump. dispatch_jump.
      by iApply (dispatch_return _ _ _ _ _ _ _ _ _ false Ha Hb Htag with "Ha Hb Hview").
  Qed.

  Theorem wp_PyBuffer_IsContiguous api c f :
    fntbl_entry api (impl_PyBuffer_IsContiguous c f) -∗
    fntbl_entry c impl__IsCContiguous -∗ fntbl_entry f impl__IsFortranContiguous -∗
    contiguous_api api.
  Proof.
    iIntros "#Hapi #Hc #Hf !>" (p tag order base g [Htag Hg]) "Hview".
    iApply (wp_call (val_of_loc api) [val_of_loc p; tag] with "Hapi").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ (proj1 Htag))|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst. inversion H2; subst.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (dispatch_post a b p base g (contiguous order g)). iSplitL.
      + by iApply (wps_dispatch _ _ _ _ _ _ _ _ _ Ha Hb Htag Hg with "Hc Hf Ha Hb Hview").
      + iIntros (v) "(Ha & Hb & %Hv & Hview)". simpl. iFrame "Ha Hb".
        iSplitR; first done. iExists (contiguous order g). by iFrame.
  Qed.
End Dispatch.
