From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields BufferMethods GCLinkFields GCNewFrame InitFrame
  IndexedFrame ListNewObject GCNewVarCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record gc_variable := GCVariable {
  gv_file : loc; gv_bad : loc; gv_extent : loc; gv_gc : gc_new_env; gv_init : init_env
}.

Definition gc_variable_body e :=
  impl__PyObject_GC_NewVar (gv_file e) (gv_bad e) (init_variable (gv_init e))
    (gv_extent e) (prefix_size (gv_gc e)) (allocate_gc (gv_gc e)).

Section Allocation.
  Context `{!refinedcG Σ}.
  Implicit Types (t : loc) (iv : val) (Φ : val -> iProp Σ).

  Definition variable_init e t iv Φ (p : loc) :=
    (WP Call (Val (init_variable (gv_init e))) [Val p; Val t; Val iv]
       {{ _, Φ (val_of_loc p) }})%I.

  Definition variable_allocation e t iv Φ pre size :=
    (⌜is_Some (val_to_Z size u64)⌝ ∗
      WP Call (Val (allocate_gc (gv_gc e))) [Val t; Val size; Val pre]
        {{ list_allocation (Φ (val_of_loc NULL_loc)) (variable_init e t iv Φ) }})%I.

  Definition variable_request e t iv n Φ :=
    (if decide (n < 0) then
       WP Call (Val (gv_bad e)) [Val (gv_file e); Val (i2v 1900 i32)]
         {{ _, Φ (val_of_loc NULL_loc) }}
     else WP call_ptr (prefix_size (gv_gc e)) t {{ pre,
       ⌜is_Some (val_to_Z pre u64)⌝ ∗
       WP call_index (gv_extent e) t iv {{ variable_allocation e t iv Φ pre }}
     }})%I.

  Theorem wp_gc_variable e api t iv n Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (gc_variable_body e) -∗ variable_request e t iv n Φ -∗
    WP call_index api t iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hapi Hrequest".
    iApply (wp_indexed_frame (gc_variable_body e) "tp" "nitems" _ _ _ _ _ eq_refl eq_refl Hi
      with "Hapi"). iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|s [|k [|o [|? ?]]]]; try discriminate.
    indexed_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ n 0); [done|done|]. iNext.
    rewrite /variable_request. destruct (decide (n < 0)) as [Hbad|Hok].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      indexed_jump. wps_bind. rewrite /AddrOf. iApply (wp_wand with "Hrequest").
      iIntros (r) "HΦ". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
      rewrite /indexed_post. by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      indexed_jump. indexed_jump. iDestruct "Hlocals" as "(Hs & Hk & Ho & _)".
      wps_bind. iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
      iApply (wp_wand with "Hrequest"). iIntros (pre) "[%Hpre Hextent]". destruct Hpre as [u Hu].
      iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Hk) "Hk".
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hextent"). iIntros (size) "[%Hsize Halloc]". destruct Hsize as [v Hv].
      iApply (wps_store _ _ _ (IntOp u64) with "Hs"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hs) "Hs".
      wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hs Hv with "Hs"). iIntros "Hs".
      iApply (wp_int_local _ _ _ _ _ Hk Hu with "Hk"). iIntros "Hk".
      iPoseProof (forget_int _ _ _ _ Hs Hv with "Hs") as "Hs".
      iPoseProof (forget_int _ _ _ _ Hk Hu with "Hk") as "Hk".
      iApply (wp_wand with "Halloc"). iIntros (r) "Hresult".
      iDestruct "Hresult" as (p ->) "[Htest Hresult]".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Ho"); first apply val_of_loc_n_length.
      iIntros (Ho) "Ho". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
      iApply (wp_pointer_null with "Htest"). destruct (decide (p = NULL_loc)) as [->|Hne].
      + rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        indexed_jump. iApply wps_return.
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_pointer _ _ Ho with "Ho") as "Ho".
        iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
        rewrite /indexed_post /indexed_locals /=. by iFrame.
      + rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        indexed_jump. indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
        iApply (wp_wand with "Hresult"). iIntros (r) "HΦ".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        wps_bind. iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
        iApply wps_return.
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_pointer _ _ Ho with "Ho") as "Ho".
        iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
        rewrite /indexed_post /indexed_locals /=. by iFrame.
  Qed.
End Allocation.
