From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferAccess MemoryViews.
From SnakeEyes.Iris Require Import Contract Effects Temporary MemoryViews.
From SnakeEyes.CAPI Require Import Unary Binding ObjectCall Reference Forward Stack Ssize
  BufferLayout MemoryViews WithTemporary.
From SnakeEyes.Examples.MemoryViews Require Import Code.
Local Open Scope string_scope.

Section Views.
  Context `{!refinedcG Σ} {W O B K T E G : Type}.
  Variable m : view_model W O B K T E G.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable start : B -> loc.
  Variable storage : buffer B -> iProp Σ.
  Variable claim : G -> buffer B -> iProp Σ.
  Variable fmt : buffer B -> loc * Qp.
  Local Notation object := (object_api m runtime receiver owned).
  Local Notation memory := (memory_api m runtime owned start storage claim).
  Local Notation description := (buffer_api m runtime owned start storage claim fmt).
  Local Notation requested := (contiguous_api m runtime receiver owned).

  Lemma wp_from_object client api :
    fntbl_entry client (impl_client_from_object api) -∗ object api -∗ object client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h x w) "Hx Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hx Hw").
  Qed.

  Lemma wp_from_buffer client api :
    fntbl_entry client (impl_client_from_buffer api) -∗ description api -∗ description client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p arg w) "Hp Hb Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hb Hw").
  Qed.

  Lemma wp_from_memory client api :
    fntbl_entry client (impl_client_from_memory api) -∗ memory api -∗ memory client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p len flag base n how w Hargs) "Hbytes Hw".
    iPoseProof ("Hapi" $! p len flag base n how w with "[//] Hbytes Hw") as "H".
    destruct Hargs as (_ & Hsize & _ & Hmode).
    iApply (wp_forward [("data", PtrOp); ("length", IntOp ssize_t); ("mode", IntOp i32)]
      client api [val_of_loc p;len;flag] with "Hfn H"); first check_forwarder.
    unfold mode_value, int_value in Hmode. unfold index_value in Hsize. check_arguments.
  Qed.

  Lemma wp_contiguous client api :
    fntbl_entry client (impl_client_contiguous api) -∗ requested api -∗ requested client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p flag code x how order w Hargs) "Hx Hw".
    iPoseProof ("Hapi" $! p flag code x how order w with "[//] Hx Hw") as "H".
    destruct Hargs as (Hmode & [Hcode _] & _).
    iApply (wp_forward [("receiver", PtrOp); ("mode", IntOp i32); ("order", IntOp u8)]
      client api [val_of_loc p;flag;code] with "Hfn H"); first check_forwarder.
    unfold mode_value, int_value in Hmode. check_arguments.
  Qed.

  Theorem wp_shared client make drop h x w :
    fntbl_entry client (impl_client_shared make drop) -∗ object make -∗
    decref_spec runtime owned (drop_object m) drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ r, receiver h x ∗ object_post runtime owned (via_shared m x w) r }}.
  Proof.
    iIntros "Hfn #Hmake Hdrop Hloan Hx Hw".
    iApply (wp_unary_temporary runtime receiver owned (drop_object m) (from_object m)
      (from_object m) client make make drop h x w with "Hfn Hmake Hmake Hdrop Hloan Hx Hw").
  Qed.
End Views.
