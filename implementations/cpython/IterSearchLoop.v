From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Search IterSearch.
From SnakeEyes.CPython Require Import IterSearchFrame IterSearchCounter IterSearchAdvance
  IterSearchDecide IterSearchCalls IterSearchNext IterSearchExit.

Local Open Scope string_scope.

Section Loop.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver cursor owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : scan_symbols.

  (* A potentially infinite, effectful iterator needs no fuel bound.
     Each loop back-edge is guarded by actual Caesium steps. *)
  Theorem wps_iter_search_loop mode f op i it q key n w Φ :
    search_supported mode op -> scan_layout f ->
    scan_loop_calls protocol runtime receiver cursor owned class env -∗
    scan_reports protocol runtime env -∗
    cursor i it -∗ receiver q key -∗ runtime w None -∗
    sc_seq f ↦|void*| -∗ scan_running f i q -∗ scan_counter f op n -∗
    (∀ out after v, ⌜scan (max_int i64) (iterator_search protocol) op it key n w out after⌝ -∗
      ⌜val_to_Z v i64 = Some (encode_result id (-1) out).1⌝ -∗
      receiver q key -∗ runtime after (pending out) -∗ scan_stack f -∗ Φ v) -∗
    WPs Goto "#3" {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros (Hs Hl) "(#Hadvance & #Hcompare & #Hdrop) #Hreports".
    iLöb as "IH" forall (n w).
    iIntros "Hi Hq Hw Hseq Hrun Hcounter Hnext". scan_jump mode.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply (wps_scan_step protocol runtime receiver cursor owned class env mode f i it q key w Φ Hl
      with "Hadvance Hcompare Hi Hq Hw Hrun").
    iIntros (result mid Hstep) "Hi Hq Hw Hrun". destruct result as [obs|e].
    - iApply (wps_scan_decide _ _ _ _ _ obs _ Hs Hl with "Hcounter").
      destruct (decide_search (max_int i64) op n obs) as [k|r|why] eqn:Hdecision.
      + iIntros "Hcounter".
        iApply ("IH" $! k mid with "Hi Hq Hw Hseq Hrun Hcounter").
        iIntros (out after v Htail Hv) "Hq Hw Hstack".
        iApply ("Hnext" $! out after v with "[] [] Hq Hw Hstack"); last done.
        iPureIntro. eapply ScanMore; eassumption.
      + iIntros (v Hv) "Ho Hn".
        iApply (wps_scan_done protocol runtime cursor env mode f i it q mid None v r Φ Hl Hv
          with "Hdrop Hi Hw [$Hseq $Hrun $Ho] Hn").
        iIntros (after Hrelease) "Hw Hstack".
        iApply ("Hnext" $! (Returned r) after v with "[] [] Hq Hw Hstack"); last done.
        iPureIntro. eapply ScanDone; eassumption.
      + iIntros "Ho Hn".
        iApply (wps_scan_diagnostic with "Hreports Hw"). iIntros (e pending He) "Hw".
        iApply (wps_scan_fail with "Hdrop Hi Hw [$Hseq $Hrun $Ho] Hn"); first done.
        iIntros (after Hrelease) "Hw Hstack".
        iApply ("Hnext" $! (Raised e) after _ with "[] [] Hq Hw Hstack"); last done.
        iPureIntro. eapply ScanReject; eassumption.
    - iDestruct (close_counter _ _ _ Hl with "Hcounter") as "[Ho Hn]".
      iApply (wps_scan_fail with "Hdrop Hi Hw [$Hseq $Hrun $Ho] Hn"); first done.
      iIntros (after Hrelease) "Hw Hstack".
      iApply ("Hnext" $! (Raised e) after _ with "[] [] Hq Hw Hstack"); last done.
      iPureIntro. eapply ScanError; eassumption.
  Qed.
End Loop.
