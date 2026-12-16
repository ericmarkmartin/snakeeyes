From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState
  ReserveHeap InitReserve ByteArrayViewApi ByteArrayNewFrame ByteArrayNewHeader
  ByteArrayNewReserve ByteArrayCopyLoan ByteArrayCopyAccess ByteArrayCopyRelease
  ByteArrayCopyDispatch ByteArrayCopyInput ByteArrayCopyTable.
From SnakeEyes.Examples.StringBuffers Require Import Code Copy ArrayFrame ArrayFirst ArrayZero.

Local Open Scope Z_scope.

Section Linked.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).
  Implicit Types (bs : list byte).

  (* The first read may use the shared empty byte. On every route
     the client relinquishes all storage it acquired. *)
  Theorem wp_array_first_linked e client api first view get empty size r d drop
      src q v bs frac w :
    val_to_Z v i64 = Some (Z.of_nat (length bs)) -> (frac ≤ 1)%Qp ->
    array_rt e = reserve_runtime pool ->
    fntbl_entry client (impl_client_array_first api drop first) -∗
    fntbl_entry first (impl_client_first view) -∗ bytearray_entries view get empty size -∗
    array_tables token e api r d -∗ array_drop_code e drop -∗
    recovery_entries env c pool (an_oom e) -∗
    array_inventory e r -∗ heap w None -∗ array_input src q bs -∗ empty ↦{frac} [zero_byte] -∗
    WP call_index client src v {{ copy_result (byte_val <$> bs)
      (empty ↦{frac} [zero_byte] ∗ array_restored e r src q bs (recovery w))
      (empty ↦{frac} [zero_byte] ∗ array_restored e r src q bs (heap w None)) }}.
  Proof.
    iIntros (Hv Hfrac Hrt) "Hclient Hfirst Hview Htables Hdrop Hoom Hclass Hw Hsrc Hempty".
    iPoseProof (read_array_tables with "Htables") as "#Hcalls".
    iApply (wp_array_first _ _ _ _ _ _ _ _ _ _ Hv with "Hclient").
    iPoseProof (wp_array_input token env c pool t interp cls mt e api r d src q v bs w Hv Hrt
      with "Hcalls Hoom Hclass Hw Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "[[%Hu Herr]|Hok]".
    - iLeft. by iFrame.
    - iDestruct "Hok" as (p Hp) "(Htest & (Hclass & Hsrc & Hw) & Howner & Hrow)".
      iRight. iExists p. iSplit; first done. iFrame "Htest".
      iPoseProof (wp_read_copied token first view get empty size p frac bs Hfrac
        with "Hfirst Hview Hempty Hrow") as "Hread".
      iApply (wp_wand with "Hread"). iIntros (b) "($ & Hempty & Hrow)".
      iPoseProof "Hcalls" as "(_ & _ & _ & _ & _ & _ & Hrelease)".
      iPoseProof (wp_drop_copied token env c pool t interp cls mt e r d drop p bs w Hrt
        with "Hdrop Hrelease Hclass Hw Howner Hrow") as "Hdrop".
      iApply (wp_wand with "Hdrop"). iIntros (r') "[Hclass Hw]". by iFrame.
  Qed.

  (* A successful nonempty copy takes the write loan and returns
     a complete owned object. The empty path takes no data loan. *)
  Theorem wp_array_zero_linked e client api zero view get empty size r d src q v bs w :
    val_to_Z v i64 = Some (Z.of_nat (length bs)) -> array_rt e = reserve_runtime pool ->
    fntbl_entry client (impl_client_array_zero api zero) -∗
    fntbl_entry zero (impl_client_zero_first view) -∗ bytearray_entries view get empty size -∗
    array_tables token e api r d -∗ recovery_entries env c pool (an_oom e) -∗
    array_inventory e r -∗ heap w None -∗ array_input src q bs -∗
    WP call_index client src v {{ array_zero_post (array_restored e r src q bs (recovery w))
      (λ p, array_restored e r src q bs (heap w None) ∗ array_owned token e p ∗
        copied_array token p (cleared_array bs)) }}.
  Proof.
    iIntros (Hv Hrt) "Hclient Hzero Hview Htables Hoom Hclass Hw Hsrc".
    iPoseProof (read_array_tables with "Htables") as "Hcalls".
    iApply (wp_array_zero _ _ _ _ _ _ _ _ Hv with "Hclient").
    iPoseProof (wp_array_input token env c pool t interp cls mt e api r d src q v bs w Hv Hrt
      with "Hcalls Hoom Hclass Hw Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "[Herror|Hok]"; first by iLeft.
    iDestruct "Hok" as (p Hp) "(Htest & Hrestored & Howner & Hrow)".
    iRight. iExists p. iSplit; first done. iFrame "Htest".
    rewrite /array_zero_work. destruct bs as [|b bs].
    - rewrite bool_decide_false; last by intros H; apply H. by iFrame.
    - rewrite bool_decide_true; last by simpl; lia.
      iPoseProof (wp_zero_copied with "Hzero Hview Hrow") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r') "Hrow". by iFrame.
  Qed.
End Linked.
