From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch CFunctionClass
  IndexedFrame ListExtend ListExtendCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Locked.
  Context `{!refinedcG Σ}.

  Definition copied_status drop seq (Φ : val -> iProp Σ) v :=
    (⌜is_Some (val_to_Z v i32)⌝ ∗ WP call_ptr drop seq {{ _, Φ v }})%I.

  Definition extension_input loop drop p Φ v :=
    (∃ seq, ⌜v = val_of_loc seq⌝ ∗ wp_if_precond seq ∗
      if decide (seq = NULL_loc) then Φ (i2v (-1) i32)
      else WP call_pair loop p seq {{ copied_status drop seq Φ }})%I.

  (* A null result propagates the acquisition failure directly. Both
     outcomes of list_extend_fast release the acquired sequence before
     returning the saved integer. *)
  Theorem wp_list_extend_locked api msg fast drop loop p q Φ :
    fntbl_entry api (impl_list_extend_lock_held msg fast drop loop) -∗
    WP call_pair fast q msg {{ extension_input loop drop p Φ }} -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hfast".
    iApply (wp_pair_frame _ "self" "iterable" with "Hfn"); [done|done|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|out [|seq [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hout & Hseq & _)".
    indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    rewrite /AddrOf. iApply @wp_value.
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "Hfast"). iIntros (v) "Hres".
    iDestruct "Hres" as (s ->) "[Hvalid Hres]".
    iApply (wps_store _ _ _ PtrOp with "Hseq"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hseq". wps_bind. iApply wp_left_operand.
    iApply wp_cast_int_null; first done. iNext. iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ Hs with "Hseq"). iIntros "Hseq".
    iApply (wp_null_left with "Hvalid"). case_decide.
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      indexed_jump. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hs with "Hseq") as "Hseq".
      rewrite /pair_post /indexed_locals /=. by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      indexed_jump. indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hs with "Hseq"). iIntros "Hseq".
      iApply (wp_wand with "Hres"). iIntros (r) "[%Hr Hdrop]". destruct Hr as [n Hr].
      iApply (wps_store _ _ _ (IntOp i32) with "Hout"); first exact (val_to_Z_length _ _ _ Hr).
      iIntros (Ho) "Hout". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local seq s Hs) as "#Harg".
      iPoseProof (read_cast with "Harg") as "#Hcast".
      iApply ("Hcast" with "Hseq"). iIntros "Hseq".
      iApply (wp_wand with "Hdrop"). iIntros (v) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_int_local _ _ _ _ _ Ho Hr with "Hout"). iIntros "Hout".
      iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hs with "Hseq") as "Hseq".
      iPoseProof (forget_int _ _ _ _ Ho Hr with "Hout") as "Hout".
      rewrite /pair_post /indexed_locals /=. by iFrame.
  Qed.
End Locked.
