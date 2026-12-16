From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import SavedRetry.
From SnakeEyes.CAPI Require Import Binding SavedRetry.
From SnakeEyes.CPython Require Import ReserveState ReservePool ReserveHeap ReserveTake.

Section View.
  Context `{!refinedcG Σ} {W O : Type}.
  Variable r : reserve_env.
  Variable interp cls : loc.
  Variable runtime : W -> option loc -> iProp Σ.
  Variable owns : loc -> O -> iProp Σ.
  Variable input : iProp Σ.
  Variable success : O -> iProp Σ.
  Variable attempt : effect W O loc.
  Local Notation single := (attempt_post runtime pointer_value owns input success attempt).
  Local Notation error := (error_owner r interp cls).
  Local Notation reply := (retry_reply runtime owns error input success attempt).

  (* Here a failed attempt restores the abstract world. The concrete
     reserve may have lost a node, so the second projection still has
     to work at that smaller reserve. *)
  Lemma retry_view P pool w written v :
    attempt w (Raised (selected_error interp pool)) w ->
    after_retry r interp cls P pool written v -∗
    (∀ state, ⌜state = pool ∨ state = consume_reserve pool⌝ -∗
      P state v -∗ single w v) -∗ reply w written v.
  Proof.
    iIntros (Hfail) "H Hproject". destruct written as [u|].
    - iDestruct "H" as "[Hsaved H]".
      iDestruct ("Hproject" $! (consume_reserve pool) with "[] H") as (out after Hlast) "H";
        first by iRight.
      iExists (selected_error interp pool).
      iSplitL "Hsaved"; first by iApply saved_error_reference.
      iExists out, after. iSplit; last done. iPureIntro. by exists w.
    - iDestruct "H" as "[%Hptr H]".
      iDestruct ("Hproject" $! pool with "[] H") as ([x|e] after Hfirst) "H";
        first by iLeft.
      + iExists (Returned x), after. iSplit; last done.
        iPureIntro. split; last done. by exists x.
      + iDestruct "H" as "[[%Hnull _] _]".
        destruct Hptr as [p [Hv Hnz]]. change (val_to_loc v = Some NULL_loc) in Hnull.
        rewrite Hnull in Hv. by injection Hv as <-.
  Qed.
End View.
