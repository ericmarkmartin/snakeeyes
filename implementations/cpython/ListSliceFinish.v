From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody ListSlots ListSetWrite ListRegion ListMove
  ListSliceDelta ListSliceSave ListSliceCopy ListSliceMove MemMoveModel MemCopyModel ListResizeFrame
  ListSliceExit ListSliceRollback ListSliceReload ListSliceDrop ListSliceTail ListSliceGate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition slice_after l base y post :=
    (pointer_word (sv_item l) base ∗ slice_bytes l ∗ saved_item (sv_stack l) y ∗
      number (sv_tail l) (tail_bytes post) ∗ sv_index l ↦|it_layout i64|)%I.

  Lemma wps_delete_finish e f l p base pre y post cap iv jv ok Φ :
    slice_layout f -> val_to_Z iv i64 = Some (Z.of_nat (length pre)) ->
    val_to_Z jv i64 = Some (Z.of_nat (length pre) + 1) ->
    Z.of_nat (length (pre ++ post)) < cap ->
    fntbl_entry (sl_memmove e) memmove_body -∗ fntbl_entry (sl_memcpy e) memcpy_body -∗
    slice_null_drop e -∗ region_bounds base (length pre) -∗ slice_args_at f p iv jv -∗
    slice_saved l -∗ slice_result l (-1) -∗ slice_counts l -∗ slice_after l base y post -∗
    shrink_branch token e p base pre y post cap Φ ok -∗
    WPs Goto (if ok then "#19" else "#18") {{ locked_blocks e f l, locked_post e f l Φ }}.
  Proof.
    iIntros (Hlayout Hi Hj Hcap) "#Hmove #Hcopy #Hnull #B (Ha & Hb & Hc & Hinput)
      (Hbuf & Hfast & Hv & Hw) Hr (Hn & Ho & Hd) (Ht & Hs & Hstack & Htail & Hk) Hbranch".
    destruct ok.
    - iDestruct "Hbranch" as (fresh) "[Hitems Hdrop]".
      iDestruct "Ht" as "[%Ht Ht]". iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      iApply (wps_delete_reload _ _ _ _ _ _ Hlayout with "Ha Hitems Ht Hk Hn Ho").
      iIntros "Ha Hitems Ht Hk Hn Ho". iSpecialize ("Hdrop" with "Hitems").
      iApply (wps_delete_drop with "Hk Hbuf Hstack Hr Hdrop").
      iIntros "Hk Hbuf Hstack Hr HΦ".
      iDestruct "Hs" as (sv [Hs Hsv]) "Hs".
      iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs".
      iPoseProof (number_layout with "Htail") as "Htail".
      iApply (wps_delete_exit _ _ _ 0 _ ltac:(done) with "Hnull [Ha Hb Hc Hinput]
        [$Hbuf $Hfast $Hv $Hw] Hr [$Hn $Ho $Hd] [$Ht $Hs $Hstack $Htail $Hk] HΦ").
      by iApply (close_slice_args _ p _ _ _ _ Hlayout Hi Hj with "[$Ha $Hb $Hc $Hinput]").
    - iDestruct "Hbranch" as "[Hslots Hrestore]".
      iApply (wps_delete_rollback token _ _ _ _ pre y post _ _ _ _ Hlayout Hi Hj Hcap
        with "Hmove Hcopy B Hb [$Ht $Hc $Hd] Htail Hs Hbuf Hstack Hk Hslots").
      iIntros "Hb Hc Hd Hbuf Hscratch Hslots". iSpecialize ("Hrestore" with "Hslots").
      iApply (wps_delete_exit _ _ _ (-1) _ ltac:(done) with "Hnull [Ha Hb Hc Hinput]
        [$Hbuf $Hfast $Hv $Hw] Hr [$Hn $Ho $Hd] Hscratch Hrestore").
      by iApply (close_slice_args _ p _ _ _ _ Hlayout Hi Hj with "[$Ha $Hb $Hc $Hinput]").
  Qed.
End Finish.
