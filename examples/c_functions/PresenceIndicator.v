From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ExceptionCode Thread Indicator
  OptionalAttrFrame OptionalAttrIndicator.

(* A small physical state for a suspended call. Each exception uses
   the actual pending instance pointer. PyErr_Occurred borrows that
   object's type and leaves the instance installed. The logical root
   for the instance remains in the expression's protected frame. *)
Module PresenceIndicator.
  Section Thread.
    Context `{!refinedcG Σ}.
    Context {W E : Type}.
    Variable instance : E -> loc.
    Variable kind : W -> E -> loc.
    Variable tls thread : loc.
    Variable rest : W -> option E -> iProp Σ.

    Definition state w err :=
      (thread_cell tls thread ∗
        indicator_view kind thread w err (default NULL_loc (instance <$> err)) ∗ rest w err)%I.

    Lemma current : ⊢ thread_access state tls thread.
    Proof.
      iIntros "!>" (w err) "[$ H]". by iIntros "$".
    Qed.

    Lemma installed : ⊢ indicator_access state kind thread.
    Proof.
      iIntros "!>" (w err) "(Htls & Hview & Hrest)".
      iExists (default NULL_loc (instance <$> err)). iFrame "Hview".
      iIntros "Hview". by iFrame.
    Qed.

    Definition entries e current get :=
      (fntbl_entry (oa_occurred e) (impl_PyErr_Occurred current get) ∗
       fntbl_entry current (impl__PyErr_Occurred (oa_type e)) ∗
       fntbl_entry (oa_type e) impl_Py_TYPE ∗
       fntbl_entry get (impl__PyThreadState_GET tls))%I.

    Theorem probe e inner get :
      entries e inner get -∗ attr_probe state e.
    Proof.
      iIntros "(Hapi & Hinner & Htype & Hget)".
      iApply (wp_attr_probe state kind e inner get tls thread
        with "Hapi Hinner Htype Hget [] []").
      - iApply current.
      - iApply installed.
    Qed.

    Lemma pending w exc :
      state w (Some exc) -∗
      pending_cell thread (val_of_loc (instance exc)) ∗
      (pending_cell thread (val_of_loc (instance exc)) -∗ state w (Some exc)).
    Proof.
      iIntros "(Htls & [$ Htype] & Hrest)". iIntros "Hp". by iFrame.
    Qed.
  End Thread.
End PresenceIndicator.
