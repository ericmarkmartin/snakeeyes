From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Lookup Result.
From SnakeEyes.CAPI Require Import Unary Binary Stack Exception.
From SnakeEyes.CPython Require Import TypeChecks PresenceCode ReleaseCode
  OptionalAttrFrame OptionalAttrRoute OptionalAttrCustom OptionalAttrCall OptionalAttrMatch.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import Code PresenceFaultClient.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Module PresenceRelay.
  Section Relay.
    Context `{!refinedcG Σ}.

    (* An ordinary C function with exactly the tp_getattro signature.
       The dynamic name doubles as a callable. All effects of the call,
       including the exception indicator, pass through unchanged. *)
    Lemma invoke target entry p q (Φ : val -> iProp Σ) :
      fntbl_entry (fn_loc target) (impl_client_relay entry) -∗
      WP call_ptr entry q {{ Φ }} -∗ WP call_pair (fn_loc target) p q {{ Φ }}.
    Proof.
      iIntros "Hfn Hcall".
      iApply (wp_type_pair_named "receiver" "callback" with "Hfn"); try done.
      iIntros (a b Ha Hb) "Ha Hb".
      iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hcall"). iIntros (v) "HΦ". iApply wps_return.
      iFrame "HΦ". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      by iApply (forget_pointer with "Hb").
    Qed.

    Context {W O E : Type}.
    Variable model : lookup_model W O E.
    Variable runtime : W -> option E -> iProp Σ.

    Definition status err := if is_missing model Attribute err then 0 else -1.
    Definition after err w : iProp Σ :=
      if is_missing model Attribute err then
        (∃ final, ⌜clear_missing model err w final⌝ ∗ runtime final None)%I
      else runtime w (Some err).

    Definition raised entry (q : loc) err w :=
      (WP call_ptr entry q {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ runtime w (Some err) }})%I.

    (* The getter can consume and replace the type header. Matching
       occurs in its new world. Only a match licenses PyErr_Clear. *)
    Lemma failed_lookup e get target entry t p q err w :
      attr_custom e target ->
      fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
      fntbl_entry (fn_loc target) (impl_client_relay entry) -∗
      attr_matches model runtime e -∗ clear_spec runtime (clear_missing model) (oa_clear e) -∗
      attr_header p q t target -∗
      (attr_header p q t target -∗ raised entry q err w) -∗
      PresenceFault.null_read get p q (status err) (after err w).
    Proof.
      iIntros (Hcustom) "Hget Hcheck Hrelay Hmatch Hclear Hheader Hcall".
      iIntros (slot) "Hslot".
      iPoseProof (wp_PyObject_GetOptionalAttr_custom e get p q t slot target
        (λ x v, (⌜x = NULL_loc ∧ val_to_Z v i32 = Some (status err)⌝ ∗ after err w)%I)
        Hcustom with "Hget Hcheck Hheader Hslot [Hrelay Hcall Hmatch Hclear]") as "H".
      { iIntros "Hheader". iApply (invoke _ _ _ _ _ with "Hrelay").
        iApply (wp_wand with "(Hcall Hheader)"). iIntros (v) "[-> Hw]".
        iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
        rewrite decide_True; last done.
        iApply (attr_filter_from _ _ _ err w with "Hmatch Hclear Hw").
        iSplit.
        - iIntros (Hmiss) "Hw". rewrite /status /after Hmiss. by iFrame.
        - iIntros (final Hmiss Hrelease) "Hw". rewrite /status /after Hmiss.
          iSplit; first done. iExists final. by iFrame. }
      iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (x) "(Hslot & %Heq & Hout)". destruct Heq as [-> Hv]. by iFrame.
    Qed.

    Theorem failed e client api get xdec dec target entry t p q err w :
      attr_custom e target ->
      fntbl_entry client (impl_client_has_attr_checked api) -∗
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
      fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
      fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
      fntbl_entry (fn_loc target) (impl_client_relay entry) -∗
      attr_matches model runtime e -∗ clear_spec runtime (clear_missing model) (oa_clear e) -∗
      attr_header p q t target -∗
      (attr_header p q t target -∗ raised entry q err w) -∗
      WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (status err)⌝ ∗ after err w }}.
    Proof.
      iIntros (Hcustom) "Hclient Hapi Hx Hget Hcheck Hrelay Hmatch Hclear Hheader Hcall".
      iApply (PresenceFault.client_null Attribute with "Hclient Hapi Hx").
      by iApply (failed_lookup _ _ _ _ _ _ _ _ _ Hcustom
        with "Hget Hcheck Hrelay Hmatch Hclear Hheader Hcall").
    Qed.
  End Relay.
End PresenceRelay.
