From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed TwoArgs.
From SnakeEyes.CPython Require Import Fields Probe Payload Immortal FinalizerCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Count.
  Context `{!refinedcG Σ}.

  (* The finalizer starts with a zero count. Hold the entire field,
     including its high half, through each read and possible write. *)
  Lemma read_full_refcnt api p n q :
    fntbl_entry api impl_Py_REFCNT -∗
    reads_size (full_count p n q) (call_ptr api p) n.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hfull HΦ".
    iApply (wp_unary with "Hfn"). iIntros (a Q Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_read_count _ _ _ _ _ Ha with "Ha Hfull"). iIntros (v Hv) "Ha Hfull".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] Hfull").
  Qed.

  Definition installed_count n m := if immortal n then n else m.

  Lemma wp_Py_SET_REFCNT api check p v n m q :
    val_to_Z v i64 = Some m -> (immortal n = false -> q = 1%Qp) ->
    fntbl_entry api (impl_Py_SET_REFCNT check) -∗ tests_immortal check p n q -∗
    full_count p n q -∗ WP call_index api p v {{ _, full_count p (installed_count n m) q }}.
  Proof.
    iIntros (Hv Hq) "Hfn #Htest Hfull".
    iApply (wp_indexed_frame (impl_Py_SET_REFCNT check) "ob" "refcnt" _ _ _ _ _ ltac:(done) ltac:(done) Hv with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Htmp".
    iDestruct (big_sepL2_nil_inv_r with "Htmp") as %->.
    indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply ("Htest" with "Hfull"). iIntros (u Hu) "Hfull".
    iApply wps_if; first exact Hu.
    rewrite /installed_count. destruct (immortal n).
    - indexed_jump. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hv with "Hb").
      by iFrame.
    - rewrite (Hq eq_refl). indexed_jump. indexed_jump. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply (wps_write_count _ _ _ _ _ _ _ _ Ha Hv with "Ha Hfull").
      iIntros "Ha Hfull". iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hv with "Hb").
      by iFrame.
  Qed.
End Count.
