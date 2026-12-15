From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Branch Size Truth.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthCode.

Local Open Scope string_scope.

Lemma truth_layouts :
  ly_size struct__object = 16%nat /\
  ly_size struct__typeobject = 416%nat /\
  ly_size struct_number = 288%nat /\
  ly_size struct_mapping = 24%nat /\
  ly_size struct_sequence = 80%nat /\
  offset_of (sl_members struct__object) "ob_type" = Some 8%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_number" = Some 96%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_sequence" = Some 104%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_mapping" = Some 112%nat /\
  offset_of (sl_members struct__typeobject) "tp_call" = Some 128%nat /\
  offset_of (sl_members struct_number) "nb_bool" = Some 72%nat /\
  offset_of (sl_members struct_mapping) "mp_length" = Some 0%nat /\
  offset_of (sl_members struct_sequence) "sq_length" = Some 0%nat.
Proof. done. Qed.

Section Operations.
  Context `{!refinedcG Σ}.

  Lemma wp_order v u it n m (positive : bool) (Φ : val -> iProp Σ) :
    val_to_Z v it = Some n ->
    val_to_Z u it = Some m ->
    ▷ Φ (i2v (bool_to_Z (if positive then bool_decide (n > m) else bool_decide (n < m))) i32) -∗
    WP BinOp (if positive then GtOp i32 else LtOp i32)
      (IntOp it) (IntOp it) (Val v) (Val u) {{ Φ }}.
  Proof.
    iIntros (Hv Hu) "H".
    iApply (wp_binop_det_pure (i2v (bool_to_Z (if positive then bool_decide (n > m)
                                               else bool_decide (n < m))) i32)); last done.
    intros σ result. split.
    - destruct positive; inversion 1; simplify_eq/=.
      all: try match goal with H : val_of_Z _ _ None = Some _ |- _ =>
        rewrite val_of_Z_bool in H; congruence end.
    - intros ->. eapply RelOpII; [|exact Hv|exact Hu|apply val_of_Z_bool]. by destruct positive.
  Qed.

  Lemma wp_integer_cast v it n it' (Φ : val -> iProp Σ) :
    val_to_Z v it = Some n -> n ∈ it' ->
    (∀ v', ⌜val_to_Z v' it' = Some n⌝ -∗ Φ v') -∗
    WP UnOp (CastOp (IntOp it')) (IntOp it) (Val v) {{ Φ }}.
  Proof.
    iIntros (Hv Hrange) "H".
    destruct (val_of_Z_is_Some (val_to_byte_prov v) it' n Hrange) as [v' Hv'].
    iApply (wp_cast_int _ _ v' n); [done|done|].
    iNext. iApply "H". iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_not_null p (Φ : val -> iProp Σ) :
    wp_if_precond p -∗
    Φ (i2v (bool_to_Z (bool_decide (p <> NULL_loc))) i32) -∗
    WP BinOp (NeOp i32) PtrOp PtrOp (Val p) (Val NULL_loc) {{ Φ }}.
  Proof.
    iIntros "Hp HΦ".
    iApply (wp_binop_det (i2v (bool_to_Z (bool_decide (p <> NULL_loc))) i32)).
    iIntros (σ) "Hσ".
    iDestruct (wp_if_precond_heap_loc_eq with "Hp Hσ") as %Heq.
    iApply fupd_mask_intro; first done. iIntros "HE".
    iSplit; last first. { iNext. iMod "HE". by iFrame. }
    iPureIntro. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc _ = _). revert select (val_to_loc _ = _).
      rewrite !val_to_of_loc. intros [= <-] [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite Heq. intros [= <-].
      revert select (val_of_Z _ _ _ = _).
      rewrite val_of_Z_bool negb_bool_decide_eq. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [apply val_to_of_loc|apply val_to_of_loc|exact Heq| |apply val_of_Z_bool].
      by rewrite negb_bool_decide_eq.
  Qed.

  Definition nonnull e := BinOp (NeOp i32) PtrOp PtrOp e (Val NULL_loc).

  Definition has_method sl name e :=
    LogicalAnd (IntOp i32) (IntOp i32) i32
      (nonnull e) (nonnull (use{PtrOp} (e at{sl} name))%E).

  (* The truth code explicitly compares both pointers against NULL before
     applying &&. Its second read occurs only with an existing table. *)
  Lemma wp_has_method P e l sl name target (Φ : val -> iProp Σ) :
    is_Some (index_of sl.(sl_members) name) ->
    reads_ptr P e l -∗ P -∗ nullable_method l sl name target -∗
    (P -∗ nullable_method l sl name target -∗ Φ (i2v (if target is Some _ then 1 else 0) i32)) -∗
    WP has_method sl name e {{ Φ }}.
  Proof.
    intros Hname. iIntros "#Hread HP Hmethod HΦ". rewrite /has_method /LogicalAnd /nonnull.
    wp_bind. iApply ("Hread" with "HP"). iIntros "HP". wp_bind.
    iDestruct "Hmethod" as "[%Hnull|Hfield]".
    - destruct Hnull as (-> & ->).
      iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_false (NULL_loc <> NULL_loc)); last by intros H; apply H.
      iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      iApply ("HΦ" with "HP"). by iLeft.
    - iDestruct (field_bounds with "Hfield") as "#Hbounds".
      iDestruct (loc_in_bounds_has_alloc_id with "Hbounds") as %[id Hid].
      iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
      rewrite (bool_decide_true (l <> NULL_loc)); last by intros ->.
      iApply (wp_if_int _ _ _ _ _ 1); first done.
      iPoseProof (read_field _ _ _ sl name (default NULL_loc (fn_loc <$> target)) Hname
        with "Hread") as "#Hmethod".
      set check := (use{PtrOp} (e at{sl} name))%E. wp_bind. subst check.
      iApply ("Hmethod" with "[$HP $Hfield]"). iIntros "[HP Hfield]". wp_bind.
      destruct target as [a|]; simpl.
      + iApply (wp_not_null with "[]"); first by rewrite /wp_if_precond /fn_loc.
        rewrite (bool_decide_true (fn_loc a <> NULL_loc)); last by discriminate.
        iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
        iApply ("HΦ" with "HP"). by iRight.
      + iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
        rewrite (bool_decide_false (NULL_loc <> NULL_loc)); last by intros H; apply H.
        iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
        iApply ("HΦ" with "HP"). by iRight.
  Qed.

  Definition type_member name (f a : loc) : expr :=
    (use{PtrOp} ((LValue (Call (Val f)
      [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)) ]))
      at{struct__typeobject} name))%E.

  Lemma read_type_member name f a p t m :
    is_Some (index_of struct__typeobject.(sl_members) name) ->
    has_layout_loc a void* ->
    fntbl_entry f impl_Py_TYPE -∗ reads_ptr
      ((a ↦ val_of_loc p ∗ object_type p t) ∗ ptr_field t struct__typeobject name m)
      (type_member name f a) m.
  Proof.
    intros Hname Ha. iIntros "#Hfn". iApply read_field; first done.
    iIntros "!>" (Φ) "[Ha Htype] HΦ". iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (wp_Py_TYPE _ p t with "Hfn") as "#Hcall".
    iApply ("Hcall" with "Htype"). iIntros "Htype". iApply "HΦ". iFrame.
  Qed.

  (* Both truth functions allocate one integer temporary named res. *)
  Definition truth_blocks fn (a res : loc) :=
    subst_stmt [("v", val_of_loc a); ("res", val_of_loc res)] <$> f_code fn.

  Definition truth_stack it a res (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ res ↦|it_layout it| ∗ Φ v)%I.

  Lemma wp_truth_stack api fn it p Φ :
    f_args fn = [("v", void*)] -> f_local_vars fn = [("res", it_layout it)] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a res, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗ res ↦|it_layout it| -∗
      WPs Goto "#0" {{ truth_blocks fn a res, truth_stack it a res Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|res [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Hres _]".
      iExists (truth_stack it a res Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Hres").
      + iIntros (v) "(Ha & Hres & HΦ)". by iFrame.
  Qed.
End Operations.

Local Ltac truth_jump :=
  iApply wps_goto; [rewrite /truth_blocks lookup_fmap /=; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Negate.
  Context `{!refinedcG Σ} {E : Type}.

  (* Logical negation changes the encoding of a successful truth value.
     A negative status is returned as it stands. *)
  Lemma wp_PyObject_Not api test p (Φ : api_result bool E -> iProp Σ) :
    fntbl_entry api (impl_PyObject_Not test) -∗
    run (truth_binding IsTrue test) p Φ -∗ run (truth_binding LogicalNot api) p Φ.
  Proof.
    iIntros "Hfn Hcall".
    iApply (wp_truth_stack _ _ i32 with "Hfn"); [done|done|done|].
    iIntros (a res Ha) "Ha Hres". truth_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Harg".
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iDestruct "Hv" as (out Hn) "HΦ".
    set n := (encode_result (truth_int IsTrue) (-1) out).1 in Hn.
    have Hlayout := val_to_Z_length _ _ _ Hn.
    iApply (wps_store _ _ _ (IntOp i32) with "Hres"); first done.
    iIntros (Hres) "Hres". wps_bind. wp_bind.
    iApply (wp_deref with "Hres"); [by right|apply val_to_of_loc|exact Hres|done|].
    iNext. iIntros (st) "Hres". rewrite (mem_cast_id_int _ _ _ Hn).
    iApply (wp_order _ _ _ n 0 false); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    subst n. destruct out as [[|]|e].
    all: truth_jump.
    1,2: truth_jump.
    all: wps_bind.
    1,2: wp_bind.
    all: iApply (wp_deref with "Hres"); [by right|apply val_to_of_loc|exact Hres|done|].
    all: iNext; iIntros (st') "Hres"; rewrite (mem_cast_id_int _ _ _ Hn).
    1,2: iApply (wp_int_eq _ _ _ _ 0 _ Hn); first done.
    1,2: iNext.
    all: iApply wps_return; iSplitL "Ha";
      [iExists (val_of_loc p); iFrame; eauto using val_of_loc_n_length|].
    all: iSplitL "Hres"; [iExists v; by iFrame|].
    - iExists (Returned true). by iFrame.
    - iExists (Returned false). by iFrame.
    - iExists (Raised e). by iFrame.
  Qed.
End Negate.
