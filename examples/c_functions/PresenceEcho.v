From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Lookup.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceWrappers Increment Retain
  ReferenceCounts CountWord Immortal Decrement Presence PresenceCode
  OptionalAttrFrame OptionalAttrRoute OptionalAttrCustom OptionalAttrCall.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import Code EchoBody PresenceLast.

Local Open Scope Z_scope.

Module PresenceEcho.
  Section Echo.
    Context `{!refinedcG Σ}.

    Definition entries target :=
      (∃ retain xinc inc,
        fntbl_entry (fn_loc target) (impl_client_echo retain) ∗
        fntbl_entry retain (impl_Py_IncRef xinc) ∗
        fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) ∗ fntbl_entry inc ReferenceCode.impl_Py_INCREF)%I.

    (* A string used as a dynamic name may be a subclass instance.
       Echo returns that very instance with a second reference. *)
    Lemma read_name e get target t p q slot n :
      attr_custom e target -> 0 < n -> q ≠ NULL_loc ->
      fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
      attr_header p q t target -∗ entries target -∗ low_count q n -∗ slot ↦|void*| -∗
      WP Call (Val get) [Val p; Val q; Val slot] {{ v,
        ⌜val_to_Z v i32 = Some 1⌝ ∗ slot ↦ val_of_loc q ∗
        attr_header p q t target ∗ low_count q (incremented n) }}.
    Proof.
      iIntros (Hcustom Hn Hnz) "Hget Hchecks Hheader Hfn Hcount Hslot".
      iDestruct "Hfn" as (retain xinc inc) "(Hecho & Hr & Hx & Hi)".
      iAssert (loc_in_bounds q 0) as "#Hbounds".
      { iDestruct "Hcount" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iPoseProof (wp_PyObject_GetOptionalAttr_custom e get p q t slot target
        (λ x v, (⌜x = q ∧ val_to_Z v i32 = Some 1⌝ ∗
          attr_header p q t target ∗ low_count q (incremented n))%I)
        Hcustom with "Hget Hchecks Hheader Hslot [Hecho Hr Hx Hi Hcount]") as "H".
      { iIntros "Hheader".
        iPoseProof (wp_echo_once _ _ (val_of_loc p) q (low_count q (incremented n))
          (val_of_loc_n_length _ p) with "Hecho [Hr Hx Hi Hcount]") as "Hcall".
        { iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc q) with "Hr").
          iApply (wp_Py_XINCREF _ _ _ _ _ (val_to_of_loc q) with "Hx Hi").
          rewrite decide_False; last done. iExists n. iFrame. iSplit; first done.
          by iIntros "$". }
        iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hcount]". iExists q.
        iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
        rewrite decide_False; last done. by iFrame. }
      iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (x) "(Hslot & %Heq & Hheader & Hcount)".
      destruct Heq as [-> Hv]. by iFrame.
    Qed.

    Lemma drop_name xdec dec dealloc test q n :
      0 < n < max_int i32 -> q ≠ NULL_loc ->
      PresenceLast.entries xdec dec dealloc test -∗
      low_count q (incremented n) -∗ upper_half q -∗
      WP call_ptr xdec q {{ _, low_count q n ∗ upper_half q }}.
    Proof.
      iIntros (Hn Hnz) "Hentries Hcount Hupper".
      change (0 < n < 2147483647) in Hn.
      have Hsmall : incremented n = n + 1.
      { rewrite /incremented Z.min_l; first done. change (n + 1 ≤ 4294967295). lia. }
      rewrite Hsmall.
      iDestruct (join_count with "Hcount Hupper") as (r [Hbad| ->]) "[Hword Hclose]".
      { change (n + 1 = 4294967295) in Hbad. lia. }
      have Hnext : 0 < n + 1 ≤ max_int i32 by change (0 < n + 1 ≤ 2147483647); lia.
      iApply (PresenceLast.wp_release _ _ _ _ _ (n + 1) _
        Hnext Hnz with "Hentries Hword").
      rewrite /release_next /immortal bool_decide_false;
        last (rewrite /immortal_threshold; lia).
      rewrite decide_False; last lia. replace (n + 1 - 1) with n by lia.
      iIntros "Hword". iModIntro. iApply ("Hclose" with "[] [] Hword").
      - iPureIntro. change (0 ≤ n ≤ 4294967295). lia.
      - iPureIntro. change (n + 1 = 4294967295 -> n = n + 1). lia.
    Qed.

    (* The supplied owner survives because the temporary acquired by
       client_echo is the one discarded in PyObject_HasAttrWithError.
       No deallocator or exception-service contract is needed. *)
    Theorem balanced e client api get xdec dec dealloc test target t p q n :
      attr_custom e target -> 0 < n < max_int i32 -> q ≠ NULL_loc ->
      fntbl_entry client (impl_client_has_attr_checked api) -∗
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
      fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
      entries target -∗ PresenceLast.entries xdec dec dealloc test -∗
      attr_header p q t target -∗ low_count q n -∗ upper_half q -∗
      WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗
        attr_header p q t target ∗ low_count q n ∗ upper_half q }}.
    Proof.
      iIntros (Hcustom Hn Hnz) "Hclient Hapi Hget Hchecks Hecho Hdrop Hheader Hcount Hupper".
      iApply (wp_forward_pair with "Hclient").
      iApply (wp_presence_path Attribute with "Hapi"). iIntros (slot) "Hslot".
      iPoseProof (read_name _ _ _ _ _ _ _ _ Hcustom (proj1 Hn) Hnz
        with "Hget Hchecks Hheader Hecho Hcount Hslot") as "H".
      iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hslot & Hheader & Hcount)".
      iExists q,1. iFrame "Hslot". iSplit; first done.
      iPoseProof (drop_name _ _ _ _ _ _ Hn Hnz with "Hdrop Hcount Hupper") as "Hdrop".
      iApply (wp_wand with "Hdrop").
      iIntros (ignored) "[Hcount Hupper]". by iFrame.
    Qed.
  End Echo.
End PresenceEcho.
