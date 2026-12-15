From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Iteration Search IterSearch.
From SnakeEyes.CPython Require Import TypeError TypeErrorLinks GetIterFrame GetIterSlot
  GetIterMissing GetIter IterSearchFrame IterSearchCalls IterSearchExit
  IterSearchDiagnose SearchApi IterSearchApi.

Section Search.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable m : search_protocol W O S E.
  Variable code : S -> addr.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned cursor_ref : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : scan_symbols.
  Variable e : getiter_symbols.

  Definition search_acquisition : iProp Σ :=
    (fntbl_entry (sc_get_iter env) (getiter_body e Synchronous) ∗
      getiter_entries (search_iterators m) code runtime receiver owned cursor_ref e Synchronous ∗
      scan_live runtime receiver ∗ scan_live runtime cursor_ref ∗
      scan_type_matches m runtime env ∗
      search_diagnostic_fields runtime receiver (gi_error e) m env)%I.

  (* One type_error helper handles both the missing iterator and the
     subsequent replacement of a matching TypeError by the search. *)
  Lemma wp_search_acquisition :
    sc_diagnose env = gi_diagnose e -> search_acquisition -∗
    scan_get_calls m runtime receiver cursor_ref env ∗ scan_diagnose_calls m runtime receiver env.
  Proof.
    iIntros (He) "(#Hget & #Hentries & #Hreceiver & #Hcursor & #Hmatch & #Hfields)".
    iSplit.
    - iFrame "Hreceiver Hcursor". by iApply (wp_PyObject_GetIter with "Hget Hentries").
    - iFrame "Hmatch". iDestruct "Hentries" as "(_ & _ & [#Htype _] & [#Herror _])".
      iApply (wp_search_type_error with "[] Htype Hfields"). by rewrite He.
  Qed.

  Theorem wp_acquiring_search mode op api :
    sc_diagnose env = gi_diagnose e -> search_supported mode op ->
    fntbl_entry api (scan_body env mode) -∗ search_acquisition -∗
    scan_loop_calls m runtime receiver cursor_ref owned class env -∗ scan_reports m runtime env -∗
    iter_search_spec (iterator_search m) runtime receiver op api.
  Proof.
    iIntros (Hshared Hmode) "Hfn Hacquire Hloop Hreports".
    iDestruct (wp_search_acquisition Hshared with "Hacquire") as "[Hget Hdiagnose]".
    iApply (wp_iter_search_body m runtime receiver cursor_ref owned class env mode op api Hmode
      with "Hfn [$Hget $Hdiagnose $Hloop $Hreports]").
  Qed.
End Search.
