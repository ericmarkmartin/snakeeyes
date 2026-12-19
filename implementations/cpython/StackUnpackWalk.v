From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ssize.
From SnakeEyes.CPython Require Import ProtocolCode ReserveCells TuplePutCode StackUnpackFrame
  StackUnpackScan StackUnpackStep.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Walk.
  Context `{!refinedcG Σ}.

  (* Copy one dense row per successful PyDict_Next, stopping on its
     first zero result. The actual cursor can jump over deleted cells. *)
  Lemma wps_su_walk dict e f k names dst m pre rows pos R Φ :
    m = length (pre ++ rows) -> Z.of_nat m ≤ max_int i64 ->
    fntbl_entry (su_type e) ProtocolCode.impl_Py_TYPE -∗
    fntbl_entry (su_set e) impl_PyTuple_SET_ITEM -∗
    loc_in_bounds names (ly_size struct_tupleobject) -∗
    pointer_word (su_kwargs f) k -∗ number (su_pos f) pos -∗
    su_key f ↦|void*| -∗ su_value f ↦|void*| -∗
    su_builder f names dst m pre -∗ su_scan e k rows pos R -∗
    (pointer_word (su_kwargs f) k -∗ su_pos f ↦|it_layout i64| -∗
      su_key f ↦|void*| -∗ su_value f ↦|void*| -∗
      su_builder f names dst m (pre ++ rows) -∗ R -∗
      WPs Goto "#9" {{ su_blocks dict e f, Φ }}) -∗
    WPs Goto "#7" {{ su_blocks dict e f, Φ }}.
  Proof.
    revert pre pos. induction rows as [|row rest IH]; intros pre pos Hlen Hfit;
      iIntros "#Htype #Hset #Hb [%Hk Hk] Hpos Hkey Hvalue Hbuilder Hscan Hnext";
      su_jump; rewrite /AddrOf; wps_bind; iApply wp_call_bind; iApply @wp_value; simpl;
      iApply (wp_ptr_local _ _ _ Hk with "Hk"); iIntros "Hk";
      do 3 iApply @wp_value;
      iApply (wp_wand with "(Hscan Hpos Hkey Hvalue)"); iIntros (v) "Hstep".
    - iDestruct "Hstep" as "(%Hv & Hpos & Hkey & Hvalue & HR)".
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iPoseProof (number_layout with "Hpos") as "Hpos". rewrite app_nil_r.
      by iApply ("Hnext" with "[$Hk] Hpos Hkey Hvalue Hbuilder HR").
    - iDestruct "Hstep" as (j [Hv Hpos]) "(Hpos & Hkey & Hvalue & Hpair)".
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      have Hroom : (length pre < m)%nat by rewrite length_app length_cons in Hlen; lia.
      iApply (wps_su_pair _ _ _ _ _ _ _ row _ _ Hroom Hfit
        with "Htype Hset Hb Hbuilder Hkey Hvalue Hpair").
      iIntros "Hbuilder Hkey Hvalue Hscan".
      have Hlen' : m = length ((pre ++ [row]) ++ rest) by rewrite -app_assoc.
      iApply (IH _ j Hlen' Hfit with "Htype Hset Hb [$Hk] Hpos Hkey Hvalue Hbuilder Hscan [Hnext]");
        first done.
      by rewrite -app_assoc.
  Qed.
End Walk.
