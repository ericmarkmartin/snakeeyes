From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Lookup Errors.
From SnakeEyes.CAPI Require Import Exception.
From SnakeEyes.CPython Require Import ExceptionCode Thread Indicator ExceptionMatch Raised
  Clear Subtype GivenFields GivenTuple Given ReleaseCode Release
  OptionalAttrFrame OptionalAttrMatch.

(* Code used after a custom tp_getattro returns NULL. The release of
   the exception and the discard of a successful attribute result
   are different calls, potentially on different objects. *)
Record attr_helpers := AttrHelpers {
  ah_thread_get : loc; ah_tls : loc;
  ah_match : loc; ah_given : loc; ah_current : loc;
  ah_tests : given_symbols; ah_groups : group_symbols; ah_sub : subtype_symbols;
  ah_clear : loc; ah_restore : loc; ah_reset : restore_symbols;
  ah_dec : loc; ah_dealloc : loc; ah_test : loc
}.

Section Errors.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable view : exception_view W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable kind : W -> E -> loc.
  Variable borrow : loc -> O -> iProp Σ.
  Variable own : loc -> E -> iProp Σ.
  Variable other : E -> E -> W -> W -> Prop.
  Variable e : attr_symbols.
  Variable lib : attr_helpers.
  Local Notation get := (ah_thread_get lib).
  Local Notation reset := (ah_reset lib).

  Definition attr_helper_entries :=
    (fntbl_entry get (impl__PyThreadState_GET (ah_tls lib)) ∗
     fntbl_entry (oa_matches e) (impl_PyErr_ExceptionMatches (ah_match lib) get) ∗
     fntbl_entry (ah_match lib)
       (impl__PyErr_ExceptionMatches (ah_given lib) (ah_current lib)) ∗
     fntbl_entry (ah_current lib) (impl__PyErr_Occurred (given_type (ah_tests lib))) ∗
     given_entries (ah_tests lib) (ah_groups lib) (ah_sub lib) (ah_given lib) ∗
     fntbl_entry (oa_clear e) (impl_PyErr_Clear (ah_clear lib) get) ∗
     fntbl_entry (ah_clear lib) (impl__PyErr_Clear (ah_restore lib)) ∗
     fntbl_entry (ah_restore lib) (restore_body reset) ∗
     fntbl_entry (restore_set reset) (impl__PyErr_SetRaisedException (restore_xdecref reset)) ∗
     fntbl_entry (restore_xdecref reset) (ReleaseCode.impl_Py_XDECREF (ah_dec lib)) ∗
     fntbl_entry (ah_dec lib) (ReleaseCode.impl_Py_DECREF (ah_dealloc lib) (ah_test lib)) ∗
     fntbl_entry (ah_test lib) impl_snakeeyes_immortal_bit)%I.

  Definition attr_release (next : option E) :=
    match next with
    | None => clear_missing model
    | Some fresh => other fresh
    end.

  Definition attr_helper_access t :=
    (thread_access runtime (ah_tls lib) t ∗ indicator_access runtime kind t ∗
     pending_access runtime own t ∗ pending_class runtime kind borrow view ∗
     attr_exception_global model runtime borrow view e ∗
     given_heap view (ah_sub lib) runtime borrow ∗
     release_counts runtime own (λ exc next, attr_release next exc) (ah_dealloc lib))%I.

  (* Class comparison uses the class of the installed exception and
     follows the concrete subtype traversal. If clearing is necessary,
     the indicator is reset before the old reference is released. *)
  Theorem wp_attr_exceptions t :
    attr_helper_entries -∗ attr_helper_access t -∗
    attr_matches model runtime e ∗ clear_spec runtime (clear_missing model) (oa_clear e).
  Proof.
    iIntros "(#Hget & #Hapi & #Hmatch & #Hcurrent & #Hgiven & #Hreset & #Hclear &
        #Hrestore & #Hset & #Hx & #Hdec & #Htest)
      (#Htls & #Hview & #Hpending & #Hclass & #Hglobal & #Hheap & #Hrelease)".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iSplit.
    - iPoseProof (wp_PyErr_GivenExceptionMatches with "Hgiven Hheap") as "#Hgiven_test".
      iDestruct "Hgiven" as "(_ & (#Htype & _) & _)".
      iPoseProof (wp__PyErr_Occurred with "Hcurrent Htype Hview") as "#Hread".
      iApply (attr_matches_from with "Hglobal").
      by iApply (wp_PyErr_ExceptionMatches with "Hapi Hmatch Hthread Hread Hclass Hgiven_test").
    - iPoseProof (wp_Py_XDECREF with "Hx Hdec Htest Hrelease") as "#Hdrop".
      iPoseProof (wp__PyErr_SetRaisedException _ _ attr_release
        with "Hset Hpending Hdrop") as "#Hreplace".
      iPoseProof (wp__PyErr_Clear with "Hclear Hrestore Hreplace") as "#Hdone".
      by iApply (wp_PyErr_Clear with "Hreset Hthread Hdone").
  Qed.
End Errors.
