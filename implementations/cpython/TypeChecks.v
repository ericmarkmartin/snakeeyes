From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Binary Branch Protocol.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps TruthDispatch ProtocolCode Probe.

Local Open Scope string_scope.

Definition same_type (t base : loc) := bool_decide (t.2 = base.2).

Section TypeChecks.
  Context `{!refinedcG Σ}.

  Lemma wp_type_pair_named left_arg right_arg api fn p base (Φ : val -> iProp Σ) :
    f_args fn = [(left_arg, void*); (right_arg, void*)] -> f_local_vars fn = [] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a b, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ val_of_loc base -∗
       WPs Goto "#0" {{ local_blocks fn left_arg right_arg a b, local_post a b Φ }}) -∗
    WP call_pair api p base {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc base] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (local_post a b Φ). iSplitL.
      + iApply ("Hbody" with "[] [] Ha Hb"); done.
      + iIntros (v) "(Ha & Hb & HΦ)". by iFrame.
  Qed.

  Lemma wp_type_pair api fn p base (Φ : val -> iProp Σ) :
    f_args fn = [("ob", void*); ("type", void*)] -> f_local_vars fn = [] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a b, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ val_of_loc base -∗
       WPs Goto "#0" {{ local_blocks fn "ob" "type" a b, local_post a b Φ }}) -∗
    WP call_pair api p base {{ Φ }}.
  Proof. apply (wp_type_pair_named "ob" "type"). Qed.

  Lemma read_Py_IS_TYPE_from api get_type p t base P R :
    valid_pointer R t -∗ valid_pointer R base -∗
    reads_ptr P (call_ptr get_type p) t -∗ fntbl_entry api (impl_Py_IS_TYPE get_type) -∗
    reads_flag (P ∗ R) (call_pair api p base) (same_type t base).
  Proof.
    iIntros "#Ht #Hbase #Htype #Hfn !>" (Φ) "[Hobj HR] HΦ".
    iAssert (loc_in_bounds t 0) as "#Hbt". { iDestruct ("Ht" with "HR") as "[$ _]". }
    iAssert (loc_in_bounds base 0) as "#Hbb". { iDestruct ("Hbase" with "HR") as "[$ _]". }
    iApply (wp_type_pair with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iPoseProof (read_receiver_type_from _ a p t P Ha with "Htype") as "#Hget".
    iApply ("Hget" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    set tv := val_of_loc t. wp_bind. subst tv. iPoseProof (read_local b base Hb) as "#Hlocal".
    iApply ("Hlocal" with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop with "Hbt Hbb");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Ht" with "HR") as "[_ $]". }
    iSplit. { iDestruct ("Hbase" with "HR") as "[_ $]". }
    iNext. iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iApply ("HΦ" with "[] [$Hobj $HR]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_Py_IS_TYPE api get_type p t base R :
    valid_pointer R t -∗ valid_pointer R base -∗
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry api (impl_Py_IS_TYPE get_type) -∗
    reads_flag (object_type p t ∗ R) (call_pair api p base) (same_type t base).
  Proof.
    iIntros "Ht Hbase Hget Hfn".
    iApply (read_Py_IS_TYPE_from with "Ht Hbase [Hget] Hfn").
    by iApply wp_Py_TYPE.
  Qed.

  Lemma flag_call_pair P Q R e e' api p q b :
    reads_ptr P e p -∗ reads_ptr Q e' q -∗ reads_flag R (call_pair api p q) b -∗
    reads_flag ((P ∗ Q) ∗ R) (Call (Val api) [e; e']) b.
  Proof.
    iIntros "#Hfirst #Hsecond #Hfn !>" (Φ) "((HP & HQ) & HR) HΦ".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hfirst" with "HP"). iIntros "HP".
    iApply ("Hsecond" with "HQ"). iIntros "HQ".
    iApply ("Hfn" with "HR"). iIntros (v Hv) "HR".
    by iApply ("HΦ" with "[] [$HP $HQ $HR]").
  Qed.

  Lemma flag_or_if P a b x y :
    reads_flag P a x -∗
    (□ (⌜x = false⌝ -∗ reads_flag P b y)) -∗
    reads_flag P (LogicalOr (IntOp i32) (IntOp i32) i32 a b) (x || y).
  Proof.
    iIntros "#Ha #Hb !>" (Φ) "HP HΦ". rewrite /LogicalOr.
    iApply (flag_branch with "Ha HP"). iIntros "HP". destruct x.
    - iApply @wp_value. by iApply ("HΦ" with "[] HP").
    - iPoseProof ("Hb" with "[]") as "#Hread"; first done.
      iApply (flag_branch with "Hread HP"). iIntros "HP".
      destruct y; iApply @wp_value; by iApply ("HΦ" with "[] HP").
  Qed.

  Definition family_view t base is_subtype (family : bool) : iProp Σ :=
    (∃ (R : iProp Σ) sub, ⌜family = (same_type t base || sub)⌝ ∗ R ∗
       valid_pointer R t ∗ valid_pointer R base ∗
       □ (⌜same_type t base = false⌝ -∗ reads_flag R (call_pair is_subtype t base) sub))%I.

  Lemma read_PyObject_TypeCheck api is_subtype is_type get_type p t base family :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry is_type (impl_Py_IS_TYPE get_type) -∗
    fntbl_entry api (impl_PyObject_TypeCheck is_subtype is_type get_type) -∗
    reads_flag (object_type p t ∗ family_view t base is_subtype family)
      (call_pair api p base) family.
  Proof.
    iIntros "#Htype #His #Hfn !>" (Φ) "[Hobj Hview] HΦ".
    iDestruct "Hview" as (R sub ->) "(HR & #Ht & #Hbase & #Hsub)".
    iApply (wp_type_pair with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Harg".
    iPoseProof (read_local b base Hb) as "#Hparent".
    iPoseProof (read_Py_IS_TYPE _ _ p with "Ht Hbase Htype His") as "#Hexact".
    iPoseProof (flag_call_pair with "Harg Hparent Hexact") as "#Hleft".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (flag_or_if _ _ (Call (Val is_subtype)
      [receiver_type get_type a; (use{PtrOp} (Val b))%E]) _ sub with "Hleft []") as "#Hcheck".
    { iIntros "!> %H". iPoseProof ("Hsub" with "[]") as "#Hright"; first done.
      iPoseProof (flag_call_pair with "Hget Hparent Hright") as "#Hsecond".
      iApply (flag_access with "[] Hsecond").
      iIntros "!> (($ & $) & ($ & $))". iIntros "((($ & $) & $) & $)". }
    iApply ("Hcheck" with "[$Ha $Hb $Hobj $HR]").
    iIntros (v Hv) "((Ha & Hb) & Hobj & HR)".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iApply ("HΦ" with "[] [$Hobj HR]"); first done.
    iExists R, sub. iFrame "HR Ht Hbase Hsub". done.
  Qed.
End TypeChecks.
