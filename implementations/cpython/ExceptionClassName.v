From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors ExceptionFields.
From SnakeEyes.CAPI Require Import Unary ExceptionFields CString.
From SnakeEyes.CPython Require Import Fields ExceptionFieldsCode.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof.

Local Open Scope string_scope.

Lemma exception_class_layout :
  ly_size struct__typeobject = 416%nat ∧
  offset_of (sl_members struct__typeobject) "tp_name" = Some 24%nat.
Proof. vm_compute. done. Qed.

Section Names.
  Context `{!refinedcG Σ}.
  Local Notation member p := (ptr_field p struct__typeobject "tp_name").

  (* In the release build there is no class assertion at runtime.
     The receiver's type-object layout is an input to this proof. *)
  Lemma wp_PyExceptionClass_Name api p name :
    fntbl_entry api impl_PyExceptionClass_Name -∗ member p name -∗
    WP call_ptr api p {{ v, ⌜v = val_of_loc name⌝ ∗ member p name }}.
  Proof.
    iIntros "Hfn Hname". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iPoseProof (read_field _ _ p struct__typeobject "tp_name" name ltac:(by eexists)
      with "Hcast") as "#Hread".
    wps_bind. iApply ("Hread" with "[$Ha $Hname]"). iIntros "[Ha Hname]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). by iFrame.
  Qed.

  Context {W O E : Type}.
  Variable m : field_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition name_storage :=
    (□ ∀ p cls w err, ⌜class_valid (view m) w cls⌝ -∗ receiver p cls -∗ runtime w err -∗
      receiver p cls ∗ ∃ name q, ⌜(q < 1)%Qp⌝ ∗ member p name ∗
        cstring_fraction name q (type_name m w cls) ∗
        (member p name -∗ cstring_fraction name q (type_name m w cls) -∗ runtime w err))%I.

  (* Only the bytes, including the terminator, leave the runtime.
     The caller gets a read fraction and a way to restore this world. *)
  Theorem exception_class_name api :
    fntbl_entry api impl_PyExceptionClass_Name -∗ name_storage -∗
    name_spec m runtime receiver api.
  Proof.
    iIntros "#Hfn #Hopen !>" (p cls w err Hvalid) "Hp Hw".
    iDestruct ("Hopen" with "[//] Hp Hw") as "[Hp H]".
    iDestruct "H" as (name q Hq) "(Hptr & Hstr & Hback)".
    iPoseProof (wp_PyExceptionClass_Name with "Hfn Hptr") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[-> Hptr]". iFrame "Hp".
    iDestruct "Hstr" as (bytes Hbytes) "Hbytes".
    iExists name, bytes, q. iFrame. iSplit.
    - iPureIntro. split; first apply val_to_of_loc. tauto.
    - iIntros "Hbytes". iApply ("Hback" with "Hptr [Hbytes]"). iExists bytes. by iFrame.
  Qed.

  Corollary wp_client_exception_name client api :
    fntbl_entry client (impl_client_exception_name api) -∗
    fntbl_entry api impl_PyExceptionClass_Name -∗ name_storage -∗
    name_spec m runtime receiver client.
  Proof.
    iIntros "Hclient Hapi Hstorage". iApply (Proof.wp_name with "Hclient").
    by iApply (exception_class_name with "Hapi Hstorage").
  Qed.
End Names.
