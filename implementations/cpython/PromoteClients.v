From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Calls.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Calls Iteration.
From SnakeEyes.Examples.Calls Require Import Code Proof.
From SnakeEyes.Examples.Iteration Require Import Code Proof.
From SnakeEyes.CPython Require Import IndexStrong ReferenceCode Retain ReferenceCounts
  PromoteCode Promote Headers.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.

  Local Notation runtime := (counted_runtime γ ptr outside rest).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation address := (λ _ : object_heap Id, ptr).

  Lemma wp_counted_promote helper inc :
    fntbl_entry helper (impl__Py_NewRef inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    retain_item runtime owned live address helper.
  Proof.
    iIntros "Hhelper Hinc".
    iApply (wp__Py_NewRef with "Hhelper Hinc []"). iApply counted_borrows.
  Qed.

  Lemma wp_counted_self_iter client api helper inc p x h :
    fntbl_entry client (impl_client_self_iter api) -∗
    fntbl_entry api (impl_PyObject_SelfIter helper) -∗
    fntbl_entry helper (impl__Py_NewRef inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    receiver p x -∗ runtime h None -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some p /\ p.2 <> 0%Z⌝ ∗
      receiver p x ∗ owned p x ∗ runtime h None }}.
  Proof.
    iIntros "Hclient Hapi Hhelper Hinc Hp Hw".
    iApply (wp_self_iter_client with "Hclient [Hapi Hhelper Hinc] Hp Hw").
    iApply (wp_PyObject_SelfIter runtime receiver owned live address _ _
      with "Hapi [Hhelper Hinc] []").
    - by iApply (wp_counted_promote with "Hhelper Hinc").
    - iApply counted_receiver_borrow.
  Qed.
End Clients.

Section ClassClient.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable model : call_model (object_heap Id) Id E.

  Local Notation runtime := (headers_runtime γ ptr outside rest).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation address := (λ _ : object_heap Id, ptr).

  Lemma wp_counted_type client api get_type helper null_error inc :
    reflects_classes model ->
    fntbl_entry client (impl_client_type api) -∗
    fntbl_entry api (impl_PyObject_Type get_type helper null_error) -∗
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry helper (impl__Py_NewRef inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ type_spec model runtime receiver owned client.
  Proof.
    iIntros (Hclasses) "Hclient Hapi Htype Hhelper Hinc".
    iApply (wp_type with "Hclient").
    iApply (wp_PyObject_Type runtime receiver owned live address model _ _ _ _
      with "Hapi Htype [Hhelper Hinc] []").
    - by iApply (wp_counted_promote with "Hhelper Hinc").
    - by iApply counted_class_borrow.
  Qed.
End ClassClient.
