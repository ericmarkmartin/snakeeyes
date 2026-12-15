From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Effects Search IterSearch.
From SnakeEyes.CPython Require Import CompareFrame CompareTruth RichCompareBool CompareClients
  GetIterFrame GetIterSearch IterSearchFrame IterSearchCalls IterSearchExit SearchApi.

Section Search.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable m : search_protocol W O S E.
  Variable truth : O -> effect W bool E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable receiver cursor owned : loc -> O -> iProp Σ.
  Variable cmp : compare_symbols.
  Variable cb : bool_symbols.
  Variable t : loc.
  Variable entered : iProp Σ.
  Variable env : scan_symbols.
  Local Notation model := (search_comparison m).
  Local Notation release := (release_item m).
  Local Notation entries :=
    (comparison_entries model truth release runtime nested receiver owned cmp cb t entered (sc_compare env)).

  (* The same Py_DECREF consumes the temporary truth-tested result
     and the current iteration item, in that order. *)
  Lemma wp_search_comparison :
    sc_decref env = cb_decref cb -> cb_cleanup model truth release ->
    entries -∗
    (□ ∀ r x, owned r x -∗ receiver r x ∗ (receiver r x -∗ owned r x)) -∗
    scan_compare_calls m runtime receiver owned env.
  Proof.
    iIntros (Hdrop Hcleanup) "#Hentries Hborrow".
    iDestruct (wp_compare_entries _ _ _ _ _ _ _ _ _ _ _ _ Hcleanup with "Hentries") as "[_ Hcmp]".
    iFrame "Hborrow Hcmp". rewrite /scan_drop Hdrop.
    iDestruct "Hentries" as "(_ & _ & (_ & _ & #Hdrop & _) & _)". done.
  Qed.

  Variable class : W -> E -> loc.
  Variable code : S -> addr.
  Variable acquire : getiter_symbols.

  Theorem wp_comparing_search mode op api :
    sc_diagnose env = gi_diagnose acquire ->
    sc_decref env = cb_decref cb -> cb_cleanup model truth release ->
    search_supported mode op ->
    fntbl_entry api (scan_body env mode) -∗
    search_acquisition m code runtime receiver owned cursor env acquire -∗
    entries -∗
    (□ ∀ r x, owned r x -∗ receiver r x ∗ (receiver r x -∗ owned r x)) -∗
    scan_next_calls m runtime cursor owned class env -∗ scan_drop_it m runtime cursor env -∗
    scan_reports m runtime env -∗ iter_search_spec (iterator_search m) runtime receiver op api.
  Proof.
    iIntros (Hshared Hdrop Hcleanup Hmode) "Hfn Hacquire Hentries Hborrow Hnext Hit Hreports".
    iPoseProof (wp_search_comparison Hdrop Hcleanup with "Hentries Hborrow") as "Hcmp".
    iApply (wp_acquiring_search m code runtime receiver owned cursor class env acquire
      mode op api Hshared Hmode with "Hfn Hacquire [$Hnext $Hcmp $Hit] Hreports").
  Qed.
End Search.
