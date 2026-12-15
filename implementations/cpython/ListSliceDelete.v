From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody ListSlots ListSetWrite ListRegion ListMove
  ListSliceDelta ListSliceSave ListSliceCopy ListSliceMove MemMoveModel MemCopyModel ListResizeFrame
  ListSliceExit ListSliceRollback ListSliceReload ListSliceDrop ListSliceTail ListSliceGate
  ListSliceFinish ListSliceDispatch ListSliceBounds ListSliceStart SizeDispatch SequenceCheck.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma index_on_suffix {A} (pre : list A) y post :
  at_index (pre ++ y :: post)%list (Z.of_nat (length pre)) = Some y.
Proof.
  unfold at_index. destruct (Z.of_nat (length pre) <? 0)%Z eqn:Hneg.
  - apply Z.ltb_lt in Hneg. lia.
  - by rewrite Nat2Z.id nth_error_app2 // Nat.sub_diag.
Qed.

Section Delete.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wps_delete_nonempty e f l p base pre y post n cap iv jv Φ :
    slice_layout f -> val_to_Z iv i64 = Some (Z.of_nat (length pre)) ->
    val_to_Z jv i64 = Some (Z.of_nat (length pre) + 1) ->
    n = Z.of_nat (length (pre ++ y :: post)) -> 1 < n -> tail_bytes post ≤ max_int i64 ->
    fntbl_entry (sl_size e) impl_Py_SIZE -∗ fntbl_entry (sl_memmove e) memmove_body -∗
    fntbl_entry (sl_memcpy e) memcpy_body -∗ slice_null_drop e -∗
    slice_args_at f p iv jv -∗ slice_saved l -∗ slice_result l (-1) -∗
    slice_counts l -∗ slice_scratch l -∗ list_header p base n cap -∗
    list_slots token base (pre ++ y :: post) cap -∗
    shrink_service token e p base n cap pre y post Φ -∗
    WPs Goto "#4" {{ locked_blocks e f l, locked_post e f l Φ }}.
  Proof.
    iIntros (Hlayout Hi Hj Hlength Hn Hlimit) "#Hsize #Hmove #Hcopy #Hnull
      (Ha & Hb & Hc & Hinput) (Hbuf & Hfast & Hv & Hw) Hr (Hcount & Ho & Hd)
      (Ht & Hs & Hstack & Htail & Hk) (Hn & Hcap & Hitems) Hslots Hshrink".
    iDestruct (list_slots_fit with "Hslots") as %Hfit.
    have Hcap : Z.of_nat (length (pre ++ post)) < cap.
    { rewrite length_app length_cons in Hfit. rewrite length_app. lia. }
    iApply (wps_delete_save _ _ _ _ _ _ Hlayout with "Ha Hitems Ho Ht Hs").
    iIntros "Ha Hitems Ho Ht Hs".
    iApply (wps_delete_copy _ _ _ _ _ _ _ _ _ _ _ Hlayout Hi (index_on_suffix pre y post)
      with "Hcopy Hslots Hb Ht Hs Hbuf Hstack Hd").
    iIntros "Hslots Hb Ht Hs Hbuf Hstack Hd".
    iApply (wps_delete_tail token _ _ _ _ _ pre y post _ _ _ _ Hlayout Hj Hlength Hlimit
      with "Hsize Hmove Ha [$Ht $Hc $Hd] Htail Hn Hslots").
    iIntros "#B Ha (Ht & Hc & Hd) Htail Hn Hslots".
    iApply (wps_delete_gate _ _ _ _ _ _ n _ pre y post _ _ Hlayout ltac:(lia)
      with "Hsize Ha Hd [$Hn $Hcap $Hitems] Hslots Hshrink").
    iIntros (ok) "Ha Hd Hbranch".
    by iApply (wps_delete_finish token _ _ _ p base pre y post _ _ _ ok _ Hlayout Hi Hj Hcap
      with "Hmove Hcopy Hnull B [$Ha $Hb $Hc $Hinput] [$Hbuf $Hfast $Hv $Hw] Hr
        [$Hcount $Ho $Hd] [$Ht $Hs $Hstack $Htail $Hk] Hbranch").
  Qed.

  Definition delete_entries e api : iProp Σ :=
    (slice_dispatch e api ∗ fntbl_entry (sl_locked e) (slice_locked e) ∗
      fntbl_entry (sl_size e) impl_Py_SIZE ∗ fntbl_entry (sl_memmove e) memmove_body ∗
      fntbl_entry (sl_memcpy e) memcpy_body ∗ slice_null_drop e)%I.

  Definition deletion_service e p base n cap pre y post (Φ : val -> iProp Σ) :=
    (if decide (n = 1) then
      list_header p base n cap -∗ list_slots token base (pre ++ y :: post) cap -∗
      WP call_ptr (sl_clear e) p {{ _, Φ (i2v 0 i32) }}
    else shrink_service token e p base n cap pre y post Φ)%I.

  (* Delete an arbitrary in-bounds element with NULL replacement. The
     header is available to helpers, including the release callback, as
     soon as the corresponding branch of the implementation allows. *)
  Theorem wp_PyList_SetSlice_one e api p t flags base pre y post n cap iv jv Φ :
    feature flags (1 ≪ 25) = true -> val_to_Z iv i64 = Some (Z.of_nat (length pre)) ->
    val_to_Z jv i64 = Some (Z.of_nat (length pre) + 1) ->
    n = Z.of_nat (length (pre ++ y :: post)) -> tail_bytes post ≤ max_int i64 ->
    delete_entries e api -∗ object_type p t -∗ type_flags t flags -∗
    list_header p base n cap -∗ list_slots token base (pre ++ y :: post) cap -∗
    (object_type p t -∗ type_flags t flags -∗
      deletion_service e p base n cap pre y post Φ) -∗
    WP slice_call api p iv jv {{ Φ }}.
  Proof.
    iIntros (Hflag Hi Hj Hlength Hlimit) "(Hdispatch & Hfn & #Hsize & #Hmove & #Hcopy & #Hnull)
      Htype Hflags (Hn & Hcap & Hitems) Hslots Hservice".
    have Hbounds : 0 ≤ Z.of_nat (length pre) < n.
    { rewrite length_app length_cons in Hlength. lia. }
    iApply (wp_PyList_SetSlice_delete _ _ _ _ _ _ _ _ _ _ Hflag Hi Hj
      with "Hdispatch Htype Hflags"). iIntros "Htype Hflags".
    iSpecialize ("Hservice" with "Htype Hflags").
    iApply (wp_locked_frame _ _ _ _ _ _ _ Hi Hj with "Hfn").
    iIntros (f l Hlayout) "Hargs Hspace".
    iApply (wps_delete_start _ _ _ _ _ _ _ Hlayout with "Hargs Hspace").
    iIntros "Hargs Hsaved Hr Hcount Ho Hd Hscratch".
    iApply (wps_delete_clip _ _ _ _ _ _ _ _ _ Hlayout Hi Hj Hbounds with "Hsize Hn Hargs").
    iIntros "Hn Hargs".
    iApply (wps_delete_delta _ _ _ _ _ _ _ n _ Hlayout Hi Hj ltac:(lia)
      with "Hsize Hn Hargs Hcount Ho Hd").
    iIntros "Hn Hargs Hcounts".
    rewrite /deletion_service. destruct (decide (n = 1)).
    - iApply (wps_delete_clear _ _ _ _ _ _ _ _ _ Hlayout Hi Hj
        with "Hnull Hargs Hsaved Hr Hcounts Hscratch [Hservice Hn Hcap Hitems Hslots]").
      by iApply ("Hservice" with "[$Hn $Hcap $Hitems] Hslots").
    - by iApply (wps_delete_nonempty _ _ _ _ _ pre y post n _ _ _ _ Hlayout Hi Hj Hlength
        ltac:(lia) Hlimit with "Hsize Hmove Hcopy Hnull Hargs Hsaved Hr Hcounts Hscratch
          [$Hn $Hcap $Hitems] Hslots Hservice").
  Qed.
End Delete.
