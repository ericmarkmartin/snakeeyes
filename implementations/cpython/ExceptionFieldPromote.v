From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceWrappers Retain
  ExceptionFieldsCode ExceptionFieldCell ExceptionFieldRead.

Definition required_field f := match f with Args => true | _ => false end.

Record exception_reader := ExceptionReader {
  ef_cast : loc; ef_retain : loc; ef_nullable : loc; ef_inc : loc
}.

Section Counted.
  Context `{!refinedcG Σ}.

  Definition exception_reads f api e :=
    (fntbl_entry api (exception_getter f (ef_cast e) (ef_retain e)) ∗
     fntbl_entry (ef_cast e) impl__PyBaseExceptionObject_cast ∗
     fntbl_entry (ef_inc e) impl_Py_INCREF ∗
     if required_field f then fntbl_entry (ef_retain e) (impl__Py_NewRef (ef_inc e))
     else fntbl_entry (ef_retain e) (impl__Py_XNewRef (ef_nullable e)) ∗
       fntbl_entry (ef_nullable e) (impl_Py_XINCREF (ef_inc e)))%I.

  Definition promote_field f q (Q : iProp Σ) : iProp Σ :=
    if required_field f then (⌜q ≠ NULL_loc⌝ ∗ can_retain q Q)%I
    else if decide (q = NULL_loc) then Q else can_retain q Q.

  (* Run both the accessor and the actual reference helper. Only the
     args getter requires a non-null field. A promotion returns exactly
     the raw bytes loaded, even for a noncanonical null. *)
  Theorem wp_exception_get_counted f api e p v q (Φ : val -> iProp Σ) :
    val_to_loc v = Some q ->
    exception_reads f api e -∗ exception_cell p f v -∗
    (exception_cell p f v -∗ promote_field f q (Φ v)) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hv) "(Hapi & Hcast & Hinc & Hretain) Hcell Hnext".
    iApply (wp_exception_getter with "Hapi Hcast Hcell"). iIntros "Hcell".
    iSpecialize ("Hnext" with "Hcell").
    rewrite /promote_field. destruct (required_field f).
    - iDestruct "Hnext" as "[%Hnz Hcount]".
      iApply (wp_reference_inline _ _ _ _ _ Hv with "Hretain").
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      by iApply (wp_retain with "Hinc Hcount").
    - iDestruct "Hretain" as "[Hretain Hxinc]".
      iApply (wp_reference_inline _ _ _ _ _ Hv with "Hretain").
      by iApply (wp_Py_XINCREF _ _ _ _ _ Hv with "Hxinc Hinc Hnext").
  Qed.
End Counted.
