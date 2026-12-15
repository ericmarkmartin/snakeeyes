From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Indexed Array.
From SnakeEyes.Examples.Indexed Require Import Code Proof.
From SnakeEyes.CPython Require Import IndexedCode IndexError IndexBorrow IndexStrong IndexedClients
  UnsignedIndex ReferenceCode Retain ReferenceCounts.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Local Notation deps := (read_dependencies model runtime receiver owned_ref live address).
  Local Notation spec := (array_read_spec model runtime receiver owned_ref live address).

  Lemma wp_unsigned_list_client access env client api :
    family access = ListPayload ->
    fntbl_entry client (read_client access api) -∗ fntbl_entry api (read_body access env) -∗
    deps access env -∗ fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗
    spec access client.
  Proof.
    iIntros (Hlist) "#Hclient Hapi Hdeps Hguard".
    iPoseProof (wp_cpython_read model runtime receiver owned_ref live address access env api
      with "Hapi Hdeps [Hguard]") as "#Hspec".
    { rewrite Hlist. by iApply (wp_unsigned_index with "Hguard"). }
    iIntros "!>" (p iv items x w i Hi Hitems) "Hp Hw".
    by iApply (wp_read_client _ _ _ _ _ _ access _ _ _ _ i _ _ _ Hi Hitems
      with "Hclient Hspec Hp Hw").
  Qed.

  Lemma wp_negative_list access env client api p iv i x w items :
    family access = ListPayload -> val_to_Z iv ssize_t = Some i -> i < 0 ->
    contents model ListPayload w x = Some items ->
    fntbl_entry client (read_client access api) -∗ fntbl_entry api (read_body access env) -∗
    deps access env -∗ fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, ⌜index_failure model OutOfBounds w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hlist Hi Hneg Hitems) "Hclient Hapi Hdeps Hguard Hp Hw".
    iPoseProof (wp_unsigned_list_client access env client api Hlist with
      "Hclient Hapi Hdeps Hguard") as "#Hread".
    iPoseProof ("Hread" $! p iv items x w i with "[] [] Hp Hw") as "Hcall"; first done.
    { by rewrite Hlist. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as (out after Hread) "Hresult".
    destruct Hread as [item Hhit|e after _ Hmiss].
    - rewrite /at_index (proj2 (Z.ltb_lt i 0) Hneg) in Hhit. discriminate.
    - iDestruct "Hresult" as "(%Hnull & _ & Hw)". iSplit; first done.
      iExists e, after. by iFrame.
  Qed.
End Clients.

Section Counted.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable model : array_model (object_heap Id) Id E.

  Local Notation runtime := (counted_runtime γ ptr outside rest).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation address := (λ _ : object_heap Id, ptr).

  Lemma wp_counted_unsigned_list env client api inc :
    fntbl_entry client (impl_client_list_ref api) -∗
    fntbl_entry api (strong_body env) -∗
    index_dependencies model runtime receiver live address ListPayload env -∗
    fntbl_entry (idx_get_ref env) (list_ref_body env) -∗
    fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗
    fntbl_entry (idx_retain env) (impl__Py_NewRef inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    array_read_spec model runtime receiver owned live address ListStrong client.
  Proof.
    iIntros "Hclient Hapi Hdeps Hget Hguard Hretain Hinc".
    iApply (wp_unsigned_list_client _ _ _ _ _ _ ListStrong env client api
      with "Hclient Hapi [Hdeps Hget Hretain Hinc] Hguard"); first done.
    iFrame "Hdeps Hget". iApply (wp__Py_NewRef with "Hretain Hinc []"). iApply counted_borrows.
  Qed.
End Counted.
