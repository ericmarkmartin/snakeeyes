From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Protocol Iteration IteratorObjects IteratorDispatch
  Search IterSearch.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Iteration Calls.
From SnakeEyes.CPython Require Import ReferenceCounts Release ReleaseCounts ExceptionCode
  Raised Clear ThreadCounts Next NextError NextCounts NextHelpers NextClients
  SearchApi IterSearchFrame IterSearchCalls IterSearchExit IterSearchDiagnose
  IterSearchApi IterSearchSupport IterSearchCounts.

Section Heap.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {S E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable instance : E -> Id.
  Variable guard : Id -> iProp Σ.
  Local Notation heap := (object_heap Id).
  Variable methods : heap -> Id -> option addr.
  Variable stub : addr.
  Variable capabilities : heap -> Id -> capability -> bool.
  Variable it : next_symbols.
  Variable lib : support_symbols.
  Variable rest : heap -> iProp Σ.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable protocol : search_protocol heap Id S E.
  Variable env : scan_symbols.

  Local Notation runtime := (next_runtime γ ptr outside instance methods it lib rest).
  Local Notation state := (thread_rest γ ptr instance (support_tls lib) (next_state it)
    (slots_rest ptr methods it rest)).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation cursor := (rooted_cursor γ ptr guard).
  Local Notation class := (exception_address ptr instance).
  Local Notation caps := (next_capabilities methods stub capabilities).
  Local Notation slot := (next_address methods stub).
  Local Notation release := (released outside finalize).
  Local Notation replace := (λ err e, release (instance e) err).
  Local Notation dec := (restore_decref (support_deps lib)).
  Local Notation iters := (search_iterators protocol).

  Definition rooted_search_agreement :=
    features (iterator_objects iters) = caps /\
    release_item protocol = release /\ release_iterator iters = release /\
    clear_stop protocol = replace None /\ sc_decref env = dec.

  Definition rooted_search_entries dealloc check : iProp Σ :=
    (fntbl_entry (sc_next env) (next_body it) ∗
      fntbl_entry (sc_occurred env) (impl_PyErr_Occurred (next_occurred it) (next_get it)) ∗
      next_entries it lib ∗
      next_releases γ ptr outside instance methods it lib rest finalize dealloc check ∗
      next_callback runtime cursor owned caps slot (advance_search protocol) ∗
      given_stop runtime class (search_stop protocol) it lib ∗
      scan_iterator_valid protocol runtime cursor ∗
      get_iter_spec runtime owned cursor (features (iterator_objects iters)) (iteration_slot iters)
        (iterator_route iters) Synchronous (sc_get_iter env) ∗
      comparison_spec runtime owned owned (search_comparison protocol) RichBool (sc_compare env) ∗
      scan_diagnose_calls protocol runtime owned env ∗ scan_reports protocol runtime env)%I.

  (* StopIteration cleanup and both ordinary Py_DECREF sites share the
     same projected count cells, immortal guard and final deallocator. *)
  Lemma rooted_iter_search dealloc check :
    rooted_search_agreement ->
    rooted_search_entries dealloc check -∗
    iter_search_entries protocol runtime owned cursor owned class env.
  Proof.
    iIntros ((Hcaps & Hitem & Hcursor & Hstop & Hdec))
      "(#Hnext & #Hprobe & #Hentries & (#Hx & #Hd & #Htest & #Hfree) & #Hslot &
       #Hgiven & #Hvalid & #Hget & #Hcompare & #Hdiag & #Hreports)".
    iPoseProof (counted_release γ ptr outside state finalize dealloc with "Hfree") as "#Hcounts".
    iPoseProof (wp_Py_XDECREF with "Hx Hd Htest Hcounts") as "#Hxdecref".
    iPoseProof (decref_for_instances _ _ _ instance with "Hxdecref") as "#Hinstance".
    iPoseProof (counted_scan_drop γ ptr outside env state finalize dealloc check
      with "[] Htest Hfree") as "#Hdrop". { by rewrite Hdec. }
    iFrame "Hdiag Hreports". iSplit.
    { iFrame "Hget". iSplit; [iApply counted_scan_live|iApply counted_cursor_live]. }
    iSplit.
    - iApply (wp_scan_next_calls protocol runtime cursor owned class env it lib slot
        (exception_owned γ ptr instance) replace Hstop
          with "Hvalid [] Hnext Hprobe Hentries [] [] [] Hgiven Hinstance").
      + iApply counted_scan_live.
      + iApply counted_next_access.
      + rewrite Hcaps. iApply rooted_next_fields.
      + by rewrite Hcaps.
    - iSplit.
      + rewrite /scan_compare_calls Hitem. iFrame "Hcompare Hdrop".
        iIntros "!>" (p x) "Hroot". iFrame "Hroot". by iIntros "$".
      + rewrite /scan_drop_it Hcursor. by iApply (counted_cursor_drop with "Hdrop").
  Qed.

  Theorem wp_rooted_iter_search dealloc check mode op api :
    rooted_search_agreement -> search_supported mode op ->
    fntbl_entry api (scan_body env mode) -∗ rooted_search_entries dealloc check -∗
    iter_search_spec (iterator_search protocol) runtime owned op api.
  Proof.
    iIntros (Ha Hs) "Hfn Hentries".
    iApply (wp_iter_search_body protocol runtime owned cursor owned class env mode op api Hs
      with "Hfn [Hentries]").
    by iApply (rooted_iter_search with "Hentries").
  Qed.
End Heap.
