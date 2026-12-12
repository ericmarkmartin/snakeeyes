From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search.
From SnakeEyes.CAPI Require Import Binary Search.
From SnakeEyes.Examples.Search Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Cursor Exception : Type}.
  Variable model : search_model World Object Cursor Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition search_client op :=
    match op with
    | Contains => impl_client_contains
    | Count => impl_client_count
    | FirstIndex => impl_client_index
    end.

  Lemma wp_search_client op client api p q seq needle w :
    fntbl_entry client (search_client op api) -∗ search_spec model runtime receiver op api -∗
    receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    WP call_pair client p q {{ search_post model runtime receiver op p q seq needle w }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hq Hw".
    destruct op; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_in_client client api p q seq needle w :
    fntbl_entry client (impl_client_in api) -∗ search_spec model runtime receiver Contains api -∗
    receiver p seq -∗ receiver q needle -∗ runtime w None -∗
    WP call_pair client p q {{ search_post model runtime receiver Contains p q seq needle w }}.
  Proof. apply (wp_search_client Contains). Qed.
End Clients.
