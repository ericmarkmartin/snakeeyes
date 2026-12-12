From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Conversion.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Conversion.
From SnakeEyes.Examples.Conversion Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : conversion_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition convert_client op :=
    match op with
    | AsIndex => impl_client_index
    | AsLong => impl_client_long
    | AsFloat => impl_client_float
    end.

  Lemma wp_convert_client op client api p o w :
    fntbl_entry client (convert_client op api) -∗
    conversion_spec model runtime receiver owned_ref op api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ conversion_post runtime receiver owned_ref p o (convert_call model op o w) }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_base_client client api p i radix o w :
    val_to_Z i i32 = Some radix ->
    fntbl_entry client (impl_client_to_base api) -∗
    base_spec model runtime receiver owned_ref api -∗ receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ conversion_post runtime receiver owned_ref p o (base_call model o radix w) }}.
  Proof.
    iIntros (Hi) "Hfn #Hapi Hp Hw". iApply (wp_forward_int i32 _ _ _ _ radix with "Hfn"); first done.
    iApply ("Hapi" $! p i radix o w with "[] Hp Hw"). done.
  Qed.

  Lemma wp_index_size_client client api p q o err w :
    valid_error model w err ->
    fntbl_entry client (impl_client_number_ssize api) -∗ index_size_spec model runtime receiver api -∗
    receiver p o -∗ live_argument receiver q err -∗ runtime w None -∗
    WP call_pair client p q {{ index_size_post model runtime receiver p q o err w }}.
  Proof.
    iIntros (Hvalid) "Hfn #Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.
End Clients.
