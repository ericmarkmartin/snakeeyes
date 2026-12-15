From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps SequenceCheck ReferenceWrappers GCNewCode.

Local Open Scope string_scope.

(* The preheader for static GC types contains just the two list links.
   Such objects have neither managed fields nor inline values. *)
Definition plain_gc_flags flags :=
  feature flags 16384 = true ∧ feature flags 24 = false ∧ feature flags 4 = false.

Section TypeInfo.
  Context `{!refinedcG Σ}.

  Definition basic_size t n := int_field t struct__typeobject "tp_basicsize" i64 n.
  Definition collector_flags t flags := int_field t struct__typeobject "tp_flags" u64 flags.

  Lemma wp__PyObject_SIZE api t n :
    n ∈ u64 -> fntbl_entry api impl__PyObject_SIZE -∗ basic_size t n -∗
    WP call_ptr api t {{ v, ⌜val_to_Z v u64 = Some n⌝ ∗ basic_size t n }}.
  Proof.
    iIntros (Hn) "Hapi Hsize".
    iApply (wp_reference_frame _ _ "type" _ t with "Hapi"); try done; first apply val_to_of_loc.
    iIntros (a Ha) "Ha". iApply wps_goto; first by rewrite /reference_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
    iPoseProof (read_local _ t Ha) as "#Hread".
    iApply (read_int_field _ _ _ struct__typeobject "tp_basicsize" i64 n _
      ltac:(by eexists) with "Hread Ha Hsize"). iIntros (v Hv) "Ha Hsize".
    iApply (wp_integer_cast _ _ _ _ _ Hv Hn). iIntros (u Hu). iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp__PyType_HasFeature api t flags u mask :
    val_to_Z u u64 = Some mask ->
    fntbl_entry api impl__PyType_HasFeature -∗ collector_flags t flags -∗
    WP Call (Val api) [Val t;Val u] {{ v,
      ⌜val_to_Z v i32 = Some (bool_to_Z (feature flags mask))⌝ ∗ collector_flags t flags }}.
  Proof.
    iIntros (Hu) "Hapi Hflags". have Hlen := val_to_Z_length _ _ _ Hu.
    iApply (wp_call (val_of_loc api) [val_of_loc t;u] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|m ? rest ? Hm Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hm & _)".
      iExists (λ v, (a ↦|void*| ∗ m ↦|it_layout u64| ∗
        ⌜val_to_Z v i32 = Some (bool_to_Z (feature flags mask))⌝ ∗ collector_flags t flags)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hm & Hpost)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_left_operand. iApply wp_left_operand.
      iPoseProof (read_local a t Ha) as "#Hlocal".
      iApply (read_int_field _ _ _ struct__typeobject "tp_flags" u64 flags _
        ltac:(by eexists) with "Hlocal Ha Hflags"). iIntros (v Hv) "Ha Hflags".
      iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hm Hu with "Hm"). iIntros "Hm".
      iApply (wp_int_arithop _ _ _ _ flags mask (Z.land flags mask)); [done|done|done|done|].
      iIntros (r Hr). iNext. iApply wp_right_operand.
      iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
      iApply (wp_int_ne _ _ _ (Z.land flags mask) 0); [by eapply val_to_of_Z|done|].
      iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hm Hu with "Hm") as "Hm".
      iFrame. by rewrite i2v_bool_Some.
  Qed.

  Lemma wp_gc_test api a t flags (me : expr) mask (Φ : val -> iProp Σ) :
    has_layout_loc a void* ->
    fntbl_entry api impl__PyType_HasFeature -∗ a ↦ val_of_loc t -∗ collector_flags t flags -∗
    WP me {{ v, ⌜val_to_Z v u64 = Some mask⌝ }} -∗
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z (feature flags mask))⌝ -∗
      a ↦ val_of_loc t -∗ collector_flags t flags -∗ Φ v) -∗
    WP Call (Val api) [(use{PtrOp} (Val a))%E;me] {{ Φ }}.
  Proof.
    iIntros (Ha) "Hapi Ha Hflags Hmask Hnext". iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hmask"). iIntros (u Hu).
    iPoseProof (wp__PyType_HasFeature _ _ _ _ _ Hu with "Hapi Hflags") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hv Hflags]".
    by iApply ("Hnext" with "Hv Ha Hflags").
  Qed.
End TypeInfo.
