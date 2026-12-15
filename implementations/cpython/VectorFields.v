From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck VectorCallCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition vector_bit : Z := 1 ≪ 11.
Definition vector_field p off := p offset{it_layout u8}ₗ off.

(* Keep the lender's exact class and source share across the read.
   The last two fields are unused when vectorcall is disabled. *)
Record vector_info := VectorInfo {
  vi_type : loc;
  vi_flags : Z;
  vi_offset : Z;
  vi_share : Qp
}.

Record vector_symbols := {
  vc_feature : loc;
  vc_type : loc;
  vc_copy : loc;
  vc_get : loc;
  vc_inline : loc;
  vc_count : loc;
  vc_check : loc;
  vc_fallback : loc;
  vc_dispatch : loc
}.

Definition vector_inline_body env :=
  impl__PyVectorcall_FunctionInline (vc_feature env) (vc_type env) (vc_copy env).

Definition vector_dispatch_body env :=
  impl__PyObject_VectorcallTstate (vc_fallback env) (vc_inline env) (vc_count env) (vc_check env).

Lemma vector_layout :
  impl_Py_TYPE = ProtocolCode.impl_Py_TYPE ∧
  impl_PyType_HasFeature = ProtocolCode.impl_PyType_HasFeature ∧
  ly_size struct__typeobject = 416%nat ∧
  offset_of (sl_members struct__typeobject) "tp_vectorcall_offset" = Some 56%nat ∧
  offset_of (sl_members struct__typeobject) "tp_flags" = Some 168%nat.
Proof. done. Qed.

Definition vector_inline_blocks env (a b c d : loc) :=
  subst_stmt [("callable", val_of_loc a); ("tp", val_of_loc b);
    ("ptr", val_of_loc c); ("offset", val_of_loc d)] <$> f_code (vector_inline_body env).

Definition vector_copy (copy a c d : loc) :=
  (Call (Val copy) [@{expr} &(Val c);
    (UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)))
      at_offset{it_layout u8, PtrOp, IntOp i64} (use{IntOp i64} (Val d));
    UnOp (CastOp (IntOp u64)) (IntOp size_t) (i2v (ly_size (void*)) size_t)])%E.

Ltac vector_inline_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Fields.
  Context `{!refinedcG Σ}.

  (* The copy is bytewise. The variable offset in the callable need
     not select an aligned C lvalue for a function pointer. *)
  Definition copy_word (api : loc) : iProp Σ :=
    (□ ∀ dst src q v n, ⌜has_layout_val v void*⌝ -∗ ⌜val_to_Z n u64 = Some 8⌝ -∗
      dst ↦|void*| -∗ src ↦{q} v -∗
      WP Call (Val api) [Val dst; Val src; Val n] {{ r,
        ⌜val_to_loc r = Some dst⌝ ∗ dst ↦ v ∗ src ↦{q} v }})%I.

  Definition vector_word p off target (q : Qp) : iProp Σ :=
    (vector_field p off ↦{q} val_of_loc (pointer target))%I.

  Definition vector_fields p target info : iProp Σ :=
    (object_type p (vi_type info) ∗ type_flags (vi_type info) (vi_flags info) ∗
      if feature (vi_flags info) vector_bit then
        ⌜0 < vi_offset info⌝ ∗
        int_field (vi_type info) struct__typeobject "tp_vectorcall_offset" i64 (vi_offset info) ∗
        vector_word p (vi_offset info) target (vi_share info)
      else ⌜target = None⌝)%I.

  Definition vector_view p target : iProp Σ := (∃ info, vector_fields p target info)%I.

  Definition vector_inline_entries env : iProp Σ :=
    (fntbl_entry (vc_inline env) (vector_inline_body env) ∗
      fntbl_entry (vc_feature env) impl_PyType_HasFeature ∗
      fntbl_entry (vc_type env) impl_Py_TYPE ∗ copy_word (vc_copy env))%I.

  Lemma wp_vector_copy copy a c d p v off target q (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc d (it_layout i64) ->
    val_to_Z v i64 = Some off ->
    copy_word copy -∗ a ↦ val_of_loc p -∗ c ↦|void*| -∗ d ↦ v -∗ vector_word p off target q -∗
    (∀ r, a ↦ val_of_loc p -∗ c ↦ val_of_loc (pointer target) -∗ d ↦|it_layout i64| -∗
      vector_word p off target q -∗ Φ r) -∗
    WP vector_copy copy a c d {{ Φ }}.
  Proof.
    iIntros (Ha Hd Hv) "#Hcopy Ha Hc Hd Hword Hnext".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hword") as "#Hbounds".
    rewrite /vector_copy. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply @wp_value; first done.
    iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hd Hv with "Hd"). iIntros "Hd".
    iPoseProof (forget_int _ _ _ _ Hd Hv with "Hd") as "Hd".
    iApply wp_right_operand.
    iPoseProof (read_local _ p Ha) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ p _ _ off with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v 8 u64) 8); [done|done|]. iNext.
    iPoseProof ("Hcopy" $! c _ q _ (i2v 8 u64) with "[] [] Hc Hword") as "Hcall";
      [iPureIntro; apply val_of_loc_n_length|done|].
    iApply (wp_wand with "Hcall"). iIntros (r) "(_ & Hc & Hword)".
    by iApply ("Hnext" with "Ha Hc Hd Hword").
  Qed.
End Fields.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition vector_inline_post a b c d (Φ : val -> iProp Σ) r : iProp Σ :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ d ↦|it_layout i64| ∗ Φ r)%I.

  Lemma wp_vector_inline_frame env p (Φ : val -> iProp Σ) :
    fntbl_entry (vc_inline env) (vector_inline_body env) -∗
    (∀ a b c d, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc c void*⌝ -∗
      a ↦ val_of_loc p -∗ b ↦|void*| -∗ c ↦|void*| -∗ d ↦|it_layout i64| -∗
      WPs Goto "#0" {{ vector_inline_blocks env a b c d, vector_inline_post a b c d Φ }}) -∗
    WP call_ptr (vc_inline env) p {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc (vc_inline env)) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst. inversion Hax; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|d [|? ?]]]]; try discriminate.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & Hd & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hc") as %Hc.
      iExists (vector_inline_post a b c d Φ). iSplitL.
      + by iApply ("Hbody" with "[] [] Ha Hb Hc Hd").
      + iIntros (r) "(Ha & Hb & Hc & Hd & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
