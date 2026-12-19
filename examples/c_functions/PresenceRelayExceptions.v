From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Lookup Errors.
From SnakeEyes.CAPI Require Import Binary Lookup.
From SnakeEyes.CPython Require Import PresenceCode ReleaseCode
  OptionalAttrFrame OptionalAttrRoute OptionalAttrCustom OptionalAttrCustomApi OptionalAttrExceptions.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import Code PresenceRelay.

Module PresenceRelayExceptions.
  Section Filter.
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
    Variable thread : loc.
    Local Notation access :=
      (attr_helper_access model view runtime kind borrow own other e lib thread).

    (* The abstract runtime can use one borrowing policy for exception
       classes and another for lookup arguments and results. *)
    Theorem optional (receiver owned : loc -> O -> iProp Σ) unicode get :
      fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
      attr_dispatch model runtime receiver owned unicode e -∗
      attr_helper_entries e lib -∗ access -∗
      optional_spec model runtime receiver owned unicode Attribute get.
    Proof.
      iIntros "Hget Hcheck Hslot Hentries Haccess".
      iDestruct (wp_attr_exceptions with "Hentries Haccess") as "[Htest Hclear]".
      by iApply (wp_optional_attr_custom_api with "Hget Hcheck Hslot Htest Hclear").
    Qed.

    (* For a raised callback we only need the body of PyObject_CallNoArgs
       at this one call. Neither the receiver nor its previous class
       needs to be available for the exception test. *)
    Theorem exceptional client api get xdec dec target entry t p q err w :
      attr_custom e target ->
      fntbl_entry client (impl_client_has_attr_checked api) -∗
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
      fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
      fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
      fntbl_entry (fn_loc target) (impl_client_relay entry) -∗
      attr_helper_entries e lib -∗ access -∗ attr_header p q t target -∗
      (attr_header p q t target -∗ PresenceRelay.raised runtime entry q err w) -∗
      WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (PresenceRelay.status model err)⌝ ∗
        PresenceRelay.after model runtime err w }}.
    Proof.
      iIntros (Hcustom) "Hclient Hapi Hx Hget Hcheck Hrelay Hentries Haccess Hheader Hcall".
      iDestruct (wp_attr_exceptions with "Hentries Haccess") as "[Htest Hclear]".
      by iApply (PresenceRelay.failed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hcustom with "Hclient Hapi Hx Hget Hcheck Hrelay Htest Hclear Hheader Hcall").
    Qed.
  End Filter.
End PresenceRelayExceptions.
