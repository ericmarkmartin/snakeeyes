From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors ExceptionFields.
From SnakeEyes.CAPI Require Import CString HandleTable ExceptionFields.
From SnakeEyes.CPython Require Import ExceptionFieldsCode Fields ExceptionClassName.
From SnakeEyes.Examples.Fields Require Import Code.

Local Open Scope string_scope.

Section Classes.
  Context {W E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : field_model W Id E.
  Variable tab : table Id.
  Variable names : gmap Id (loc * Qp).
  Variable rest : W -> option E -> iProp Σ.
  Variable permission : Id -> iProp Σ.
  Local Notation ptr := (address tab).

  Definition name_row w cls (entry : loc * Qp) :=
    (⌜(entry.2 < 1)%Qp⌝ ∗
      ptr_field (ptr cls) struct__typeobject "tp_name" entry.1 ∗
      cstring_fraction entry.1 entry.2 (type_name m w cls))%I.

  Definition classes w err := (rest w err ∗ [∗ map] cls ↦ entry ∈ names, name_row w cls entry)%I.
  Definition class_handle p cls := (⌜p = ptr cls⌝ ∗ permission cls)%I.

  (* Each valid class must have a table entry. Both the field and the
     name may be shared and the remaining runtime may contain any
     unrelated objects or indicator resources. *)
  Lemma class_storage :
    (∀ w cls, class_valid (view m) w cls -> is_Some (names !! cls)) ->
    ⊢ name_storage m classes class_handle.
  Proof.
    intros Hnames. iIntros "!>" (p cls w err Hvalid) "[-> Hperm] [Hrest Hall]".
    destruct (Hnames _ _ Hvalid) as [[name q] Hlookup].
    iEval (rewrite (big_sepM_delete _ names cls _ Hlookup)) in "Hall".
    iDestruct "Hall" as "[(%Hq & Hfield & Hdata) Hall]".
    iSplitL "Hperm"; first by iFrame. iExists name, q. iFrame.
    iSplit; first done. iIntros "Hfield Hdata".
    rewrite /classes (big_sepM_delete _ names cls _ Hlookup). by iFrame.
  Qed.

  Theorem wp_names client api :
    (∀ w cls, class_valid (view m) w cls -> is_Some (names !! cls)) ->
    fntbl_entry client (impl_client_exception_name api) -∗
    fntbl_entry api impl_PyExceptionClass_Name -∗
    name_spec m classes class_handle client.
  Proof.
    iIntros (Hnames) "Hclient Hapi".
    iApply (wp_client_exception_name with "Hclient Hapi"). by iApply class_storage.
  Qed.
End Classes.
