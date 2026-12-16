From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck Payload
  ListCells ListExtendFrame ListExtendCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition extension_feature e (b : loc) :=
  Call (Val (xe_feature e)) [Call (Val (xe_type e))
    [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val b))%E]; feature_bit_expr 25].

Definition extension_length e b :=
  IfE (IntOp i32) (extension_feature e b)
    (size_call_expr (xl_size e) b) (size_call_expr (xt_size e) b).

Definition extension_source e (b : loc) :=
  let obj := UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val b))%E in
  IfE (IntOp i32) (extension_feature e b)
    (use{PtrOp} (obj at{struct_listobject} "ob_item"))%E
    (&(obj at{struct_tupleobject} "ob_item"))%E.

Section Source.
  Context `{!refinedcG Σ}.

  Definition source_fields p t flags := (object_type p t ∗ type_flags t flags)%I.

  Definition source_length (is_list : bool) p n :=
    if is_list then list_size_cell p n else var_size p n.

  Definition source_items (is_list : bool) (p src : loc) :=
    if is_list then list_items p src
    else (loc_in_bounds p (ly_size struct_tupleobject) ∗
          ⌜src = p at{struct_tupleobject}ₗ "ob_item"⌝)%I.

  Definition extension_readers e (is_list : bool) : iProp Σ :=
    (fntbl_entry (xe_type e) impl_Py_TYPE ∗
      fntbl_entry (xe_feature e) impl_PyType_HasFeature ∗
      fntbl_entry (xe_size e) impl_Py_SIZE ∗
      if is_list then fntbl_entry (xl_size e) (impl_PyList_GET_SIZE (xe_size e))
      else fntbl_entry (xt_size e) (impl_PyTuple_GET_SIZE (xe_size e)))%I.

  Lemma read_extension_feature e b q t flags is_list :
    has_layout_loc b void* -> feature flags (1 ≪ 25) = is_list ->
    fntbl_entry (xe_type e) impl_Py_TYPE -∗
    fntbl_entry (xe_feature e) impl_PyType_HasFeature -∗
    reads_flag (b ↦ val_of_loc q ∗ source_fields q t flags) (extension_feature e b) is_list.
  Proof.
    iIntros (Hb <-) "#Hget #Htest".
    iPoseProof (read_receiver_type _ b q t Hb with "Hget") as "#Htype".
    iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
      with "Htest Htype") as "#Hread".
    iApply (flag_access with "[] Hread").
    iIntros "!> (Hb & Hclass & Hflags)". iFrame. by iIntros "(($ & $) & $)".
  Qed.

  Lemma read_extension_length e b q t flags is_list n :
    has_layout_loc b void* -> feature flags (1 ≪ 25) = is_list ->
    extension_readers e is_list -∗
    reads_size (b ↦ val_of_loc q ∗ source_fields q t flags ∗ source_length is_list q n)
      (extension_length e b) n.
  Proof.
    intros Hb Hflag. iIntros "(#Hget & #Htest & #Hsize & #Hcache) !>" (Φ)
      "(Hb & Hfamily & Hlen) Hnext".
    iPoseProof (read_extension_feature e b q t flags is_list Hb Hflag
      with "Hget Htest") as "#Hflagtest".
    rewrite /extension_length.
    iApply (flag_branch with "Hflagtest [$Hb $Hfamily]"). iIntros "[Hb Hfamily]".
    destruct is_list.
    - iPoseProof (read_list_size _ q n with "Hsize") as "#Hraw".
      iPoseProof (read_cached_from "list" with "Hraw Hcache") as "#Hcached"; first discriminate.
      iPoseProof (read_size_call _ _ _ _ _ Hb with "Hcached") as "#Hcall".
      iApply ("Hcall" with "[$Hb $Hlen]"). iIntros (v Hv) "[Hb Hlen]".
      by iApply ("Hnext" with "[] [$Hb $Hfamily $Hlen]").
    - iPoseProof (read_Py_SIZE _ q n with "Hsize") as "#Hraw".
      iPoseProof (read_cached_from "tuple" with "Hraw Hcache") as "#Hcached"; first discriminate.
      iPoseProof (read_size_call _ _ _ _ _ Hb with "Hcached") as "#Hcall".
      iApply ("Hcall" with "[$Hb $Hlen]"). iIntros (v Hv) "[Hb Hlen]".
      by iApply ("Hnext" with "[] [$Hb $Hfamily $Hlen]").
  Qed.

  Lemma read_extension_source e b q t flags is_list src :
    has_layout_loc b void* -> feature flags (1 ≪ 25) = is_list ->
    extension_readers e is_list -∗
    reads_ptr (b ↦ val_of_loc q ∗ source_fields q t flags ∗ source_items is_list q src)
      (extension_source e b) src.
  Proof.
    intros Hb Hflag. iIntros "(#Hget & #Htest & _) !>" (Φ) "(Hb & Hfamily & Hsrc) Hnext".
    iPoseProof (read_extension_feature e b q t flags is_list Hb Hflag
      with "Hget Htest") as "#Hflagtest".
    iPoseProof (read_local b q Hb) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    rewrite /extension_source.
    iApply (flag_branch with "Hflagtest [$Hb $Hfamily]"). iIntros "[Hb Hfamily]".
    destruct is_list.
    - iPoseProof (read_list_items _ _ _ src with "Hcast") as "#Hread".
      iApply ("Hread" with "[$Hb $Hsrc]"). iIntros "[Hb Hsrc]".
      by iApply ("Hnext" with "[$Hb $Hfamily $Hsrc]").
    - iDestruct "Hsrc" as "[#Hbounds ->]". rewrite /AddrOf.
      set arg := UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val b))%E.
      wp_bind. subst arg. iApply ("Hcast" with "Hb"). iIntros "Hb".
      iApply (wp_get_member with "Hbounds"); [apply val_to_of_loc|by eexists|]. iNext.
      iApply ("Hnext" with "[$Hb $Hfamily]"). by iFrame "Hbounds".
  Qed.
End Source.
