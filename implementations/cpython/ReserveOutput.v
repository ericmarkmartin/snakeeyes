From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binding SavedRetry.
From SnakeEyes.CPython Require Import ReserveState ReservePool ReserveHeap ReserveTake.

Section Output.
  Context `{!refinedcG Σ}.
  Variable r : reserve_env.
  Variable interp cls : loc.

  Definition saved_slot dst (first : loc) :=
    (⌜has_layout_loc dst void* ∧ first.2 ≠ 0⌝ ∗ dst ↦ val_of_loc first ∗
      active_error r interp cls first)%I.

  Lemma stored_slot dst first :
    stored_exception (error_owner r interp cls) dst (Some first) ⊣⊢ saved_slot dst first.
  Proof.
    iSplit.
    - iDestruct 1 as (u) "[[%Hd Hdst] H]".
      iDestruct "H" as (p [Hu Hnz]) "[-> Hactive]".
      destruct (val_of_to_loc _ _ Hu) as [->|[_ ->]]; last done. by iFrame.
    - iIntros "(%Hboth & Hdst & Hactive)". destruct Hboth as [Hd Hnz].
      iExists (val_of_loc first). iSplitL "Hdst"; first by iFrame.
      iExists first. iFrame "Hactive". iPureIntro. by rewrite val_to_of_loc.
  Qed.

  (* If the C return is NULL, the store necessarily took place. Keep
     the first reference separate from the new pending exception. *)
  Lemma retry_failed (P : reserve_world -> val -> iProp Σ) pool dst v :
    val_to_loc v = Some NULL_loc ->
    (∃ written, saved_cell dst written ∗ after_retry r interp cls P pool written v) -∗
    saved_slot dst (selected_error interp pool) ∗ P (consume_reserve pool) v.
  Proof.
    iIntros (Hv) "H". iDestruct "H" as ([u|]) "[Hdst H]".
    - iDestruct "H" as "[Hsave $]". rewrite -stored_slot. iExists u.
      iFrame "Hdst". by iApply saved_error_reference.
    - iDestruct "H" as "[%Hok _]". destruct Hok as [p [Hp Hnz]].
      rewrite Hv in Hp. by injection Hp as <-.
  Qed.
End Output.
