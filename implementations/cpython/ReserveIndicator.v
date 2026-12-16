From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Exception.
From SnakeEyes.CPython Require Import Fields SizeDispatch ExceptionCode Thread Raised
  Indicator ThreadClients GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap.
From SnakeEyes.Examples.Integer Require Import Code.

Section Inspect.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable r : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c r t interp cls mt).
  Local Notation class_of_error := (λ (_ : reserve_world) (_ : loc), cls).

  (* The instance belongs to the pending reference. Borrow its actual
     type field and the class bounds from the initialized class object.
     The caller must return that very same field on closing the view. *)
  Lemma reserve_indicator_access :
    ⊢ indicator_access heap class_of_error t.
  Proof.
    iIntros "!>" (pool err) "(Hclass & Hpending & Hstore)".
    iDestruct "Hpending" as (u) "[Hcell Href]".
    destruct err as [e|].
    - iDestruct "Href" as (p [Hu Hnz]) "[-> [Htype Hactive]]".
      destruct (val_of_to_loc _ _ Hu) as [->|[_ Hnull]]; last by rewrite Hnull in Hnz.
      iAssert (loc_in_bounds cls 0) as "#Hb".
      { iDestruct "Hclass" as "(_ & _ & Hobj & _)". by iApply (field_bounds with "Hobj"). }
      iExists e. iSplitL "Hcell Htype"; first by iFrame "Hcell Htype Hb".
      iIntros "(Hcell & Htype & _)". iFrame "Hclass Hstore".
      iExists (val_of_loc e). iFrame "Hcell". iExists e. iFrame "Htype Hactive". by iSplit.
    - iDestruct "Href" as %Hu. iExists NULL_loc.
      iSplitL "Hcell"; first by iExists u; iFrame.
      iDestruct 1 as (v Hv) "Hcell". iFrame "Hclass Hstore". iExists v. by iFrame.
  Qed.

  Theorem reserve_occurred symbols api :
    indicator_entries (thread_tls c) symbols api -∗
    occurred_spec heap class_of_error api.
  Proof.
    iIntros "Hentries".
    iDestruct (wp_thread_indicator heap class_of_error (thread_tls c) t with
      "[] [] Hentries") as "[_ $]".
    - iApply reserve_thread_access.
    - iApply reserve_indicator_access.
  Qed.

  (* The public take and set APIs, followed by the indicator read.
     The old reference cannot be released by SetRaisedException because
     GetRaisedException has already cleared the thread's slot. *)
  Definition inspect_entries client :=
    (∃ symbols take get install set xdec dec occurred,
      fntbl_entry client (impl_client_restore_and_check take occurred install) ∗
      indicator_entries (thread_tls c) symbols occurred ∗
      fntbl_entry take (impl_PyErr_GetRaisedException get (indicator_get_thread symbols)) ∗
      fntbl_entry get impl__PyErr_GetRaisedException ∗
      fntbl_entry install (impl_PyErr_SetRaisedException set (indicator_get_thread symbols)) ∗
      fntbl_entry set (impl__PyErr_SetRaisedException xdec) ∗
      fntbl_entry xdec (impl_Py_XDECREF dec))%I.

  Theorem wp_reserve_restore_and_check client :
    inspect_entries client -∗ occurred_spec heap class_of_error client.
  Proof.
    iIntros "#H !>" (pool err) "Hheap".
    iDestruct "H" as (symbols take get install set xdec dec occurred)
      "(Hclient & Hentries & Htake & Hget & Hinstall & Hset & Hxdec)".
    iApply (wp_thread_restore_and_check heap class_of_error (error_owner r interp cls)
      (thread_tls c) t with "[] [] [] Hclient Hentries Htake Hget Hinstall Hset Hxdec Hheap").
    - iApply reserve_thread_access.
    - iApply reserve_indicator_access.
    - iApply reserve_pending.
  Qed.
End Inspect.
