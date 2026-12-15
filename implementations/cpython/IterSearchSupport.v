From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import IterSearch IteratorObjects IteratorDispatch.
From SnakeEyes.CAPI Require Import Iteration Exception Reference.
From SnakeEyes.CPython Require Import ExceptionCode Indicator Clear HashCondition
  Next NextError NextHelpers IterSearchFrame IterSearchCalls.

Section Support.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable cursor owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : scan_symbols.
  Variable it : next_symbols.
  Variable lib : support_symbols.
  Variable slot : W -> O -> addr.
  Variable exception_ref : loc -> E -> iProp Σ.
  Variable release : option E -> E -> W -> W -> Prop.

  Local Notation caps := (features (iterator_objects (search_iterators protocol))).
  Local Notation advance := (advance_search protocol).
  Local Notation stop := (search_stop protocol).
  Local Notation dec := (restore_xdecref (support_deps lib)).

  (* The search's outer PyErr_Occurred and PyIter_Next's inner
     StopIteration check share the very same current_exception field. *)
  Lemma wp_scan_next_calls :
    clear_stop protocol = release None ->
    scan_iterator_valid protocol runtime cursor -∗ scan_live runtime owned -∗
    fntbl_entry (sc_next env) (next_body it) -∗
    fntbl_entry (sc_occurred env) (impl_PyErr_Occurred (next_occurred it) (next_get it)) -∗
    next_entries it lib -∗ next_access runtime class exception_ref it lib -∗
    next_fields runtime cursor caps slot -∗ next_callback runtime cursor owned caps slot advance -∗
    given_stop runtime class stop it lib -∗
    decref_spec runtime exception_ref (λ e err, release err e) dec -∗
    scan_next_calls protocol runtime cursor owned class env.
  Proof.
    iIntros (Hclear) "#Hvalid #Hlive #Hnext #Hprobe #Hentries #Haccess #Hfields #Hslot #Hgiven #Hdec".
    iPoseProof (wp_next_errors _ _ _ _ release it lib with "Hentries Haccess Hgiven Hdec") as "#Herrors".
    iPoseProof (wp_next_indicator with "Hprobe Hentries Haccess") as "#Hoccurred".
    iDestruct "Hentries" as "[#Htype _]".
    iDestruct "Haccess" as "(_ & #Hindicator & _)".
    iFrame "Hvalid Hlive". iSplit.
    - rewrite Hclear. by iApply (wp_PyIter_Next with "Hnext Htype Hfields Hslot Herrors").
    - iFrame "Hoccurred". iIntros "!>" (w e) "Hw".
      iDestruct (indicator_bounds with "Hindicator Hw") as "#Hbounds".
      iFrame "Hw". by iApply wp_if_precond_alloc.
  Qed.
End Support.
