From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ObjectInit TypeInfo.
From SnakeEyes.CAPI Require Import Indexed Stack Branch ObjectInit.
From SnakeEyes.CPython Require Import Fields TruthOps SequenceCheck GenericCode GenericFrame GenericBounds.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Size.
  Context `{!refinedcG Σ}.

  Definition instance_extent h l : iProp Σ :=
    (int_field h struct__typeobject "tp_basicsize" i64 (basicsize l) ∗
     int_field h struct__typeobject "tp_itemsize" i64 (itemsize l))%I.

  (* The helper receives the actual item count. Generic allocation
     adds a spare item, while _PyObject_GC_NewVar passes nitems unchanged. *)
  Lemma wp_variable_extent api h i l n :
    val_to_Z i i64 = Some n ->
    n ∈ u64 -> basicsize l ∈ u64 -> itemsize l ∈ u64 -> n * itemsize l ∈ u64 ->
    0 ≤ extent l n ≤ max_int i64 ->
    fntbl_entry api impl__PyObject_VAR_SIZE -∗ instance_extent h l -∗
    WP call_index api h i {{ r, ⌜val_to_Z r u64 = Some (padded 8 (extent l n))⌝ ∗
      instance_extent h l }}.
  Proof.
    iIntros (Hi Hinc Hb0 Hi0 Hprod He) "Hapi [Hbasic Hitems]".
    iApply (wp_index_local "type" "nitems" "size" i64 (it_layout u64) with "Hapi");
      [done|done|done|exact Hi|].
    iIntros (a b c Ha Hb) "Ha Hb Hc".
    iApply wps_goto; first by rewrite /indexed_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local _ h Ha) as "#Hlocal".
    wps_bind. iApply wp_operand.
    iApply (read_int_field _ _ _ struct__typeobject "tp_basicsize" i64 (basicsize l) _
      ltac:(by eexists) with "Hlocal Ha Hbasic"). iIntros (u Hu) "Ha Hbasic".
    iApply (wp_integer_cast _ _ _ _ _ Hu Hb0). iIntros (v Hv).
    iApply (wps_store _ _ _ (IntOp u64) with "Hc"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hc) "Hc". wps_bind.
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_integer_cast _ _ _ _ _ Hi Hinc). iIntros (count Hcount).
    iApply wp_right_operand. iApply wp_operand.
    iApply (read_int_field _ _ _ struct__typeobject "tp_itemsize" i64 (itemsize l) _
      ltac:(by eexists) with "Hlocal Ha Hitems"). iIntros (k Hk) "Ha Hitems".
    iApply (wp_integer_cast _ _ _ _ _ Hk Hi0). iIntros (s Hs).
    iApply (wp_int_arithop _ _ _ _ n (itemsize l) (n*itemsize l));
      [exact Hcount|exact Hs|done|done|].
    iIntros (prod Hmul). iNext.
    have Hrange : extent l n ∈ u64.
    { change (0 ≤ extent l n ≤ 2^63 - 1) in He.
      change (0 ≤ extent l n ≤ 2^64 - 1). lia. }
    iApply (wp_int_arithop _ _ _ _ (basicsize l) (n*itemsize l) (extent l n));
      [exact Hv|by eapply val_to_of_Z| |exact Hrange|].
    { by rewrite /extent (Z.mul_comm (itemsize l)). }
    iIntros (total Htotal). iNext.
    have Hsum := val_to_of_Z _ _ _ _ Htotal.
    iPoseProof (forget_int _ _ _ _ Hc Hv with "Hc") as "Hc".
    iApply (wps_store _ _ _ (IntOp u64) with "Hc"); first exact (val_to_Z_length _ _ _ Hsum).
    iIntros (Hc') "Hc". wps_bind.
    iApply (wp_pad_size _ _ (c ↦ total)%I _ He with "[Hc]").
    { iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Hc Hsum with "Hc"). iIntros "Hc".
      iApply (wp_integer_cast _ _ _ _ _ Hsum Hrange). iIntros (z Hz). by iFrame. }
    iIntros (r Hr) "Hc". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hc Hsum with "Hc") as "Hc".
    rewrite /indexed_post /instance_extent. by iFrame.
  Qed.

  (* The caller passes n + 1. CPython reserves space for the extra
     item before rounding the object extent to an eight-byte multiple. *)
  Lemma wp__PyObject_VAR_SIZE api h i l n :
    val_to_Z i i64 = Some (n+1) -> generic_fits c_target l n ->
    fntbl_entry api impl__PyObject_VAR_SIZE -∗ instance_extent h l -∗
    WP call_index api h i {{ r, ⌜val_to_Z r u64 = Some (body c_target l n)⌝ ∗ instance_extent h l }}.
  Proof.
    intros Hi Hfits.
    destruct (variable_bounds _ _ Hfits) as (_ & Hinc & Hb0 & Hi0 & Hprod & He & _).
    exact (wp_variable_extent api h i l (n+1) Hi Hinc Hb0 Hi0 Hprod He).
  Qed.
End Size.
