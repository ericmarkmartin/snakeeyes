From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Reference InlineReference.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceWrappers Retain.

Section Header.
  Context `{!refinedcG Σ}.

  (* The Limited API header calls an ABI-only export. The host's
     implementation of Py_INCREF is a different function from the
     small forwarding wrapper compiled inside the client. *)
  Definition limited_newref_entries api header abi inc :=
    (fntbl_entry api (inline_reference header) ∗ fntbl_entry header (inline_count abi) ∗
      fntbl_entry abi (impl__Py_IncRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  Lemma wp_limited_reference api header abi inc p (Φ : val -> iProp Σ) :
    limited_newref_entries api header abi inc -∗ can_retain p (Φ (val_of_loc p)) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "(Hapi & Hheader & Habi & Hinc) Hcount".
    iApply (wp_inline_newref with "Hapi Hheader").
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Habi").
    by iApply (wp_retain with "Hinc Hcount").
  Qed.

  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Theorem wp_limited_newref api header abi inc :
    limited_newref_entries api header abi inc -∗ argument_counts runtime receiver owned -∗
    newref_spec runtime receiver owned api.
  Proof.
    iIntros "#Hcode #Hcounts !>" (p o w err) "Hp Hw".
    iApply (wp_limited_reference with "Hcode").
    iPoseProof (retain_argument runtime receiver owned p o w err with "Hcounts Hp Hw") as "H".
    iApply (can_retain_mono with "H"). iIntros "$". by rewrite val_to_of_loc.
  Qed.
End Header.
