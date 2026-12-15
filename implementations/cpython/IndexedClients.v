From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Indexed Reference Array.
From SnakeEyes.Examples.Indexed Require Import Code Proof.
From SnakeEyes.CPython Require Import IndexedCode IndexBounds IndexError IndexBorrow IndexStrong.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Local Notation post := (array_read_post model runtime receiver owned_ref live address).
  Local Notation deps := (index_dependencies model runtime receiver live address).

  Definition read_body access :=
    match access with
    | ListStrong => strong_body
    | ListBorrow => borrow_body ListPayload
    | TupleBorrow => borrow_body TuplePayload
    end.

  Definition read_dependencies access :=
    match access with
    | ListStrong => strong_dependencies model runtime receiver owned_ref live address
    | ListBorrow => deps ListPayload
    | TupleBorrow => deps TuplePayload
    end.

  Lemma wp_cpython_read access env api :
    fntbl_entry api (read_body access env) -∗ read_dependencies access env -∗
    (□ ∀ i, index_guard (family access) (idx_valid env) i) -∗
    array_read_spec model runtime receiver owned_ref live address access api.
  Proof.
    iIntros "Hfn Hdeps #Hvalid". destruct access.
    - by iApply (wp_PyList_GetItem _ _ _ _ _ _ env with "Hfn Hdeps Hvalid").
    - by iApply (wp_PyList_GetItemRef _ _ _ _ _ _ env with "Hfn Hdeps Hvalid").
    - by iApply (wp_PyTuple_GetItem _ _ _ _ _ _ env with "Hfn Hdeps").
  Qed.

  Lemma wp_cpython_read_client access env client api p iv i o w items :
    val_to_Z iv ssize_t = Some i -> contents model (family access) w o = Some items ->
    fntbl_entry client (read_client access api) -∗ fntbl_entry api (read_body access env) -∗
    read_dependencies access env -∗ (□ ∀ n, index_guard (family access) (idx_valid env) n) -∗
    receiver p o -∗ runtime w None -∗
    WP call_index client p iv {{ post access p items o w i }}.
  Proof.
    iIntros (Hi Hitems) "Hclient Hapi Hdeps Hvalid Hp Hw".
    iPoseProof (wp_cpython_read access env api with "Hapi Hdeps Hvalid") as "#Hspec".
    by iApply (wp_read_client _ _ _ _ _ _ access _ _ _ _ i _ _ _ Hi Hitems
      with "Hclient Hspec Hp Hw").
  Qed.

  (* Nonnegative list reads, including past-the-end reads, link the
     generated client to the generated valid_index through the API. *)
  Lemma wp_cpython_list_client (strong : bool) env client api p iv i o w items :
    let access := if strong then ListStrong else ListBorrow in
    val_to_Z iv ssize_t = Some i -> (0 <= i)%Z -> contents model ListPayload w o = Some items ->
    fntbl_entry client (read_client access api) -∗ fntbl_entry api (read_body access env) -∗
    read_dependencies access env -∗ fntbl_entry (idx_valid env) impl_valid_index -∗
    receiver p o -∗ runtime w None -∗
    WP call_index client p iv {{ post access p items o w i }}.
  Proof.
    intros access Hi Hnonnegative Hitems. iIntros "Hclient Hapi Hdeps Hvalid Hp Hw".
    subst access. destruct strong; iApply (wp_forward_index _ api _ _ i _ Hi with "Hclient").
    - by iApply (wp_PyList_GetItemRef_nonnegative _ _ _ _ _ _ env _ _ _ _ _ _ i
        Hi Hnonnegative Hitems with "Hapi Hdeps Hvalid Hp Hw").
    - by iApply (wp_PyList_GetItem_nonnegative _ _ _ _ _ _ env _ _ _ _ _ _ i
        Hi Hnonnegative Hitems with "Hapi Hdeps Hvalid Hp Hw").
  Qed.

  Lemma wp_cpython_tuple_ref_client env client api retain p iv i o w items :
    val_to_Z iv ssize_t = Some i -> contents model TuplePayload w o = Some items ->
    fntbl_entry client (impl_client_tuple_ref api retain) -∗
    fntbl_entry api (borrow_body TuplePayload env) -∗ deps TuplePayload env -∗
    xnewref_spec runtime owned_ref live address retain -∗ receiver p o -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p o ∗ ∃ out after,
      ⌜array_read model items w i out after⌝ ∗ new_ref_result runtime owned_ref out after v }}.
  Proof.
    iIntros (Hi Hitems) "Hclient Hapi Hdeps Hretain Hp Hw".
    iPoseProof (wp_PyTuple_GetItem _ _ _ owned_ref _ _ env api with "Hapi Hdeps") as "#Hspec".
    by iApply (wp_tuple_ref_client _ _ _ _ _ _ _ _ _ _ _ i _ _ _ Hi Hitems
      with "Hclient Hspec Hretain Hp Hw").
  Qed.
End Clients.
