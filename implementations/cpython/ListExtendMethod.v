From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields IndexedFrame ListCollectCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Method.
  Context `{!refinedcG Σ}.

  Definition method_status (none : loc) (Φ : val -> iProp Σ) v :=
    ((⌜val_to_Z v i32 = Some (-1)%Z⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
     (⌜val_to_Z v i32 = Some 0%Z⌝ ∗ Φ (val_of_loc none)))%I.

  (* list.extend implements Py_RETURN_NONE by returning the address of
     the immortal None object. Its internal _list_extend returns status. *)
  Lemma wp_list_extend_method none extend api p q Φ :
    fntbl_entry api (impl_list_extend none extend) -∗
    WP call_pair extend p q {{ method_status none Φ }} -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Hrun".
    iApply (wp_pair_frame _ "self" "iterable" with "Hapi"); [done|done|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    indexed_jump. wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "Hrun"). iIntros (v) "[[%Hv HΦ]|[%Hv HΦ]]".
    - iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      indexed_jump. iApply wps_return. rewrite /pair_post /indexed_locals /=. by iFrame.
    - iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      indexed_jump. indexed_jump. iApply wps_return.
      rewrite /pair_post /indexed_locals /=. by iFrame.
  Qed.

  Theorem wp__PyList_Extend none extend method api p q Φ :
    fntbl_entry api (impl__PyList_Extend method) -∗
    fntbl_entry method (impl_list_extend none extend) -∗
    WP call_pair extend p q {{ method_status none Φ }} -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Hmethod Hrun".
    iApply (wp_pair_frame _ "self" "iterable" with "Hapi"); [done|done|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (wp_list_extend_method with "Hmethod Hrun") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "HΦ". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    rewrite /pair_post /indexed_locals /=. by iFrame.
  Qed.
End Method.
