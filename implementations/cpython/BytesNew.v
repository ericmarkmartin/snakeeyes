From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Branch.
From SnakeEyes.CPython Require Import UnicodeSized Increment BytesNewFrame BytesNewMemory
  BytesNewAllocate BytesNewSize BytesNewGuard BytesNewCopy BytesNewFinish.

Local Open Scope Z_scope.

Section Constructor.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_PyBytes_FromStringAndSize_negative e api src v n (Φ : val -> iProp Σ) :
    val_to_Z v i64 = Some n -> n < 0 -> fntbl_entry api (bytes_new_body e) -∗
    WP text_set (bn_set e) (bn_system e) (bn_negative_msg e) {{ _, Φ (val_of_loc NULL_loc) }} -∗
    WP call_index api src v {{ Φ }}.
  Proof.
    iIntros (Hv Hn) "Hfn Hset".
    iApply (wp_bytes_dispatch _ _ _ _ _ _ Hv with "Hfn"). by rewrite bool_decide_true.
  Qed.

  (* The positive-size path allocates even when n = 1 if the source is null.
     Passing a nonempty source transfers a fraction only for the duration
     of the copy. *)
  Theorem wp_PyBytes_FromStringAndSize_canonical e api src q v n data refs Err R :
    val_to_Z v i64 = Some (Z.of_nat n) -> (0 < n)%nat -> (n = 1%nat -> src = NULL_loc) ->
    fntbl_entry api (bytes_new_body e) -∗ bytes_copy_entry e data -∗
    bytes_size_entries token e -∗ bytes_bounds token n -∗
    low_count (bn_type e) refs -∗ bytes_paths e n Err R -∗ bytes_argument src q n data -∗
    WP call_index api src v {{ bytes_canonical token e src q n data refs Err R }}.
  Proof.
    iIntros (Hv Hn Hone) "Hfn Hcopy Hsize Hbounds Htype Hpaths Harg".
    iApply (wp_bytes_dispatch _ _ _ _ _ _ Hv with "Hfn").
    rewrite bool_decide_false; last lia. iSplitR.
    { rewrite /bytes_may_test. case_bool_decide; last done.
      rewrite Hone; last lia. iApply wp_if_precond_null. }
    iIntros (a b c) "Ha Hb Hc".
    rewrite /bytes_new_branch bool_decide_false; last first.
    { intros [Hone' Hnz]. apply Hnz. apply Hone. lia. }
    rewrite bool_decide_false; last lia.
    by iApply (wps_bytes_fresh_canonical _ _ _ _ _ _ _ _ _ _ _ _ Hn
      with "Hcopy Hsize Hbounds Htype Hpaths Ha Hb Hc Harg").
  Qed.

  Theorem wp_PyBytes_FromStringAndSize_regular e api src q v n data refs Err R :
    val_to_Z v i64 = Some (Z.of_nat n) -> (0 < n)%nat -> (n = 1%nat -> src = NULL_loc) ->
    fntbl_entry api (bytes_new_body e) -∗ bytes_copy_entry e data -∗
    bytes_size_entries token e -∗ bytes_bounds token n -∗
    low_count (bn_type e) refs -∗ bytes_paths e n Err R -∗ bytes_argument src q n data -∗
    WP call_index api src v {{ bytes_allocated token e src q n data refs Err R }}.
  Proof.
    iIntros (Hv Hn Hone) "Hfn Hcopy Hsize Hbounds Htype Hpaths Harg".
    iPoseProof (wp_PyBytes_FromStringAndSize_canonical _ _ _ q _ _ _ _ _ _ Hv Hn Hone
      with "Hfn Hcopy Hsize Hbounds Htype Hpaths Harg") as "Hdo".
    iApply (wp_wand with "Hdo"). by iIntros (r) "[_ $]".
  Qed.
End Constructor.
