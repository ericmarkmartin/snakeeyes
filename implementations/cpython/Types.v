From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import Unary Binary Calls.
From SnakeEyes.Examples.Calls Require Import Code Proof.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck TypeCode TypeOps Subtype.

Local Open Scope string_scope.

Section Types.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : call_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition flag_fields : iProp Σ :=
    (□ ∀ p x w, ⌜is_type model w x⌝ -∗ receiver p x -∗ runtime w None -∗
       let field := type_flags p (flags model w x) in
       field ∗ (field -∗ receiver p x ∗ runtime w None))%I.

  Lemma wp_PyType_GetFlags api :
    flag_fields -∗ fntbl_entry api impl_PyType_GetFlags -∗ flags_spec model runtime receiver api.
  Proof.
    iIntros "#Hfields #Hfn !>" (p x w Htype) "Hp Hw".
    iDestruct ("Hfields" with "[] Hp Hw") as "[Hfield Hclose]"; first done.
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_local a p Ha) as "#Harg".
    iApply (read_int_field _ _ _ struct__typeobject "tp_flags" u64 (flags model w x) _
      ltac:(by eexists) with "Harg Ha Hfield"). iIntros (v Hv) "Ha Hfield".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iDestruct ("Hclose" with "Hfield") as "[Hp Hw]". by iFrame.
  Qed.

  Corollary wp_linked_type_flags client api :
    flag_fields -∗ fntbl_entry api impl_PyType_GetFlags -∗
    fntbl_entry client (impl_client_type_flags api) -∗ flags_spec model runtime receiver client.
  Proof.
    iIntros "Hfields Hfn Hclient".
    iApply (wp_flags with "Hclient"). by iApply (wp_PyType_GetFlags with "Hfields Hfn").
  Qed.

  Definition subtype_heap root : iProp Σ :=
    (□ ∀ p q x y w, ⌜is_type model w x⌝ -∗ ⌜is_type model w y⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       let fields := subtype_fields root p q (subtype model w x y) in
       fields ∗ (fields -∗ receiver p x ∗ receiver q y ∗ runtime w None))%I.

  Lemma wp_PyType_IsSubtype env api :
    subtype_heap (object_type_addr env) -∗ subtype_helpers env -∗
    fntbl_entry api (impl_PyType_IsSubtype (mro_fn env)) -∗
    subtype_spec model runtime receiver api.
  Proof.
    iIntros "#Hheap #Hhelpers #Hfn !>" (p q x y w Hx Hy) "Hp Hq Hw".
    iDestruct ("Hheap" with "[] [] Hp Hq Hw") as "[Hfields Hclose]"; try done.
    iPoseProof (read_PyType_IsSubtype _ _ p q (subtype model w x y)
      with "Hhelpers Hfn") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros (v Hv) "Hfields".
    iDestruct ("Hclose" with "Hfields") as "(Hp & Hq & Hw)". iFrame.
    by destruct (subtype model w x y).
  Qed.

  Corollary wp_linked_subtype client env api :
    subtype_heap (object_type_addr env) -∗ subtype_helpers env -∗
    fntbl_entry api (impl_PyType_IsSubtype (mro_fn env)) -∗
    fntbl_entry client (impl_client_subtype api) -∗ subtype_spec model runtime receiver client.
  Proof.
    iIntros "Hheap Hhelpers Hfn Hclient".
    iApply (wp_subtype with "Hclient").
    by iApply (wp_PyType_IsSubtype with "Hheap Hhelpers Hfn").
  Qed.
End Types.
