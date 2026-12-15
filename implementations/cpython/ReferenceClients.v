From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Reference Indexed Array.
From SnakeEyes.Examples.Dictionary Require Import Code Proof.
From SnakeEyes.Examples.Iteration Require Import Code Proof.
From SnakeEyes.Examples.Indexed Require Import Code Proof.
From SnakeEyes.CPython Require Import IndexedCode IndexError IndexBorrow IndexStrong
  IndexedClients ReferenceCode Retain ReferenceCounts.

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

  Lemma wp_counted_new_ref client api helper inc p x h err :
    fntbl_entry client (impl_client_new_ref api) -∗
    fntbl_entry api (impl_Py_NewRef helper) -∗ fntbl_entry helper (impl__Py_NewRef inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ live_argument receiver p (Some x) -∗ runtime h err -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some p⌝ ∗ live_argument receiver p (Some x) ∗
      optional_ref owned (Some x) v ∗ runtime h err }}.
  Proof.
    iIntros "Hclient Hapi Hhelper Hinc Hp Hw".
    iPoseProof (counted_arguments γ ptr outside rest) as "#Hcounts".
    iPoseProof (wp_Py_NewRef runtime receiver owned _ _ _ with "Hapi Hhelper Hinc Hcounts")
      as "#Hspec".
    by iApply (wp_new_ref_client with "Hclient Hspec Hp Hw").
  Qed.

  Lemma wp_counted_retain client api xinc inc p obj h err :
    fntbl_entry client (impl_client_retain api) -∗
    fntbl_entry api (impl_Py_IncRef xinc) -∗ fntbl_entry xinc (impl_Py_XINCREF inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ live_argument receiver p obj -∗ runtime h err -∗
    WP call_ptr client p {{ v, ⌜v = val_of_loc p⌝ ∗ live_argument receiver p obj ∗
      optional_ref owned obj v ∗ runtime h err }}.
  Proof.
    iIntros "Hclient Hapi Hxinc Hinc Hp Hw".
    iPoseProof (counted_arguments γ ptr outside rest) as "#Hcounts".
    iPoseProof (wp_Py_IncRef runtime receiver owned _ _ _ with "Hapi Hxinc Hinc Hcounts")
      as "#Hspec".
    by iApply (Iteration.Proof.wp_retain with "Hclient Hspec Hp Hw").
  Qed.

  Variable model : array_model (object_heap Id) Id E.
  Local Notation deps := (index_dependencies model runtime receiver live address).

  Lemma wp_counted_tuple_ref env client api retain helper xinc inc p iv i x h items :
    val_to_Z iv ssize_t = Some i -> contents model TuplePayload h x = Some items ->
    fntbl_entry client (impl_client_tuple_ref api retain) -∗
    fntbl_entry api (borrow_body TuplePayload env) -∗ deps TuplePayload env -∗
    fntbl_entry retain (impl_Py_XNewRef helper) -∗
    fntbl_entry helper (impl__Py_XNewRef xinc) -∗ fntbl_entry xinc (impl_Py_XINCREF inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ receiver p x -∗ runtime h None -∗
    WP call_index client p iv {{ v, receiver p x ∗ ∃ out after,
      ⌜array_read model items h i out after⌝ ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hi Hitems) "Hclient Hapi Hdeps Hretain Hhelper Hxinc Hinc Hp Hw".
    iPoseProof (counted_borrows γ ptr outside rest) as "#Hcounts".
    iPoseProof (wp_Py_XNewRef runtime owned live address _ _ _ _
      with "Hretain Hhelper Hxinc Hinc Hcounts") as "#Hspec".
    by iApply (wp_cpython_tuple_ref_client model runtime receiver owned live address
      env client api retain p iv i x h items Hi Hitems with "Hclient Hapi Hdeps Hspec Hp Hw").
  Qed.

  Lemma wp_counted_list_ref env client api inc p iv i x h items :
    val_to_Z iv ssize_t = Some i -> (0 <= i)%Z -> contents model ListPayload h x = Some items ->
    fntbl_entry client (impl_client_list_ref api) -∗
    fntbl_entry api (strong_body env) -∗ deps ListPayload env -∗
    fntbl_entry (idx_get_ref env) (list_ref_body env) -∗
    fntbl_entry (idx_valid env) impl_valid_index -∗
    fntbl_entry (idx_retain env) (impl__Py_NewRef inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    receiver p x -∗ runtime h None -∗
    WP call_index client p iv
      {{ array_read_post model runtime receiver owned live address ListStrong p items x h i }}.
  Proof.
    iIntros (Hi Hnonnegative Hitems) "Hclient Hapi Hdeps Hget Hvalid Hretain Hinc Hp Hw".
    iPoseProof (counted_borrows γ ptr outside rest) as "#Hcounts".
    iPoseProof (wp__Py_NewRef runtime owned live address _ _ with "Hretain Hinc Hcounts")
      as "#Hspec".
    iApply (wp_cpython_list_client model runtime receiver owned live address true
      env client api p iv i x h items Hi Hnonnegative Hitems
      with "Hclient Hapi [Hdeps Hget] Hvalid Hp Hw").
    by iFrame "Hdeps Hget Hspec".
  Qed.
End Clients.
