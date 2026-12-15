From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Search IterSearch Iteration IteratorDispatch.
From SnakeEyes.CAPI Require Import Stack Unary Reference Iteration.
From SnakeEyes.CPython Require Import Probe GivenFields SearchFrame SearchApi
  IterSearchFrame IterSearchCounter IterSearchCalls IterSearchNext IterSearchExit
  IterSearchLoop IterSearchDiagnose.

Local Open Scope string_scope.

Section Search.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver cursor owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : scan_symbols.
  Local Notation model := (iterator_search protocol).

  Definition iter_search_entries : iProp Σ :=
    (scan_get_calls protocol runtime receiver cursor env ∗
      scan_diagnose_calls protocol runtime receiver env ∗
      scan_loop_calls protocol runtime receiver cursor owned class env ∗
      scan_reports protocol runtime env)%I.

  Theorem wp_iter_search_body mode op api :
    search_supported mode op ->
    fntbl_entry api (scan_body env mode) -∗ iter_search_entries -∗
    iter_search_spec model runtime receiver op api.
  Proof.
    iIntros (Hs) "#Hfn ((#Hargs & #Hcursor & #Hget) & #Hdiagnose & #Hloop & #Hreports) !>".
    iIntros (p q seq key w) "Hp Hq Hw".
    iDestruct ("Hargs" with "Hp Hw") as "(#Hbp & Hp & Hw)".
    iDestruct ("Hargs" with "Hq Hw") as "(#Hbq & Hq & Hw)".
    iApply (wp_scan_frame with "Hfn"); [by destruct mode|by destruct mode|by destruct mode|].
    iIntros (f Hl) "Ha Hb Ho (Hitem & Hwrap & Hit & Hn & Hcmp)".
    have [Ha [Hb [Ho _]]] := Hl.
    scan_jump mode. wps_bind.
    iPoseProof (read_null_pair _ _ _ _ Ha Hb with "Hbp Hbq") as "#Htest".
    iApply ("Htest" with "[$Ha $Hb]"). iIntros (v Hv) "[Ha Hb]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). scan_jump mode. scan_jump mode.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hget Hp Hw)"). iIntros (r) "[Hp Hresult]".
    iDestruct "Hresult" as (result mid Hget) "Hnew". destruct result as [it|e].
    - iDestruct "Hnew" as "[Hi Hw]". iDestruct "Hi" as (i [Hr Hnz]) "Hi".
      iDestruct ("Hcursor" with "Hi Hw") as "(#Hbi & Hi & Hw)".
      iApply (wps_store_present _ _ _ _ _ _ _ _ Hr Hnz with "Hbi Hit"). iIntros "Hit".
      scan_jump mode. iApply (wps_begin_counter with "Ho Hwrap Hn"). iIntros "Hcounter".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wps_iter_search_loop protocol runtime receiver cursor owned class env mode f
        op i it q key 0 mid _ Hs Hl with "Hloop Hreports Hi Hq Hw Ha [$Hit $Hitem $Hb $Hcmp] Hcounter").
      iIntros (out after u Hscan Hu) "Hq Hw Hstack".
      iFrame "Hstack Hp Hq". iExists out, after. iSplit.
      + iPureIntro. exists (Returned it), mid. split; last done.
        by apply acquired.
      + destruct out; by iFrame.
    - iDestruct "Hnew" as "[%Hr Hw]".
      iApply (wps_store_absent _ _ _ _ _ _ _ Hr with "Hit"). iIntros "Hit".
      iApply (wps_scan_diagnose with "Hdiagnose Hp Hw Ha"); first done.
      iIntros (reason after Hdiagnose) "Hp Hw Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Ho (search_opcode_bytes op) with "Ho") as "Ho".
      iFrame "Ha Hb Ho Hitem Hwrap Hit Hn Hcmp Hp Hq".
      iExists (Raised reason), after. iSplit; last by iFrame.
      iPureIntro. exists (Raised reason), after. split; last done.
      by exists (Raised e), mid.
  Qed.

  (* The directly extracted signed increment is unreachable on both
     Count and Contains. No assumption about iterator length is needed. *)
  Theorem wp__PySequence_IterSearch op api :
    op <> FirstIndex ->
    fntbl_entry api (scan_body env SignedIncrement) -∗ iter_search_entries -∗
    iter_search_spec model runtime receiver op api.
  Proof. exact (wp_iter_search_body SignedIncrement op api). Qed.

  (* Only this spelling uses unsigned byte access for a missed index. *)
  Theorem wp_snakeeyes_iter_search op api :
    fntbl_entry api (scan_body env UnsignedIncrement) -∗ iter_search_entries -∗
    iter_search_spec model runtime receiver op api.
  Proof. exact (wp_iter_search_body UnsignedIncrement op api I). Qed.
End Search.
