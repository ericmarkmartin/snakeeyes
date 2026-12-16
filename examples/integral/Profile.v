From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Integral IndexedInteger LongOrder.
From SnakeEyes.CAPI Require Import Unary Integral IntegerProfile.
From SnakeEyes.Examples.Integral Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_extraction_client op client api p x w :
    fntbl_entry client (narrow_client op api) -∗
    extraction_spec m runtime receiver op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ extraction_post m runtime receiver op p x w }}.
  Proof.
    rewrite extraction_equiv. iIntros "Hfn #Hapi Hp Hw".
    iPoseProof ("Hapi" with "Hp Hw") as "H".
    destruct op; by iApply (wp_forward_ptr with "Hfn H").
  Qed.

  Corollary wp_compatible_client op client api p x w :
    (op = AsLongLong -> covers_failures m x w) ->
    fntbl_entry client (narrow_client op api) -∗
    extraction_spec m runtime receiver op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ narrow_post (indexed_model m) runtime receiver op p x w }}.
  Proof.
    iIntros (Hcover) "Hfn Hapi Hp Hw".
    iPoseProof (wp_extraction_compatible m runtime receiver op api p x w Hcover
      with "Hapi Hp Hw") as "H".
    destruct op; by iApply (wp_forward_ptr with "Hfn H").
  Qed.

  Corollary wp_known_client op client api p x w n :
    integer_payload (base m) w x = Some n ->
    fntbl_entry client (narrow_client op api) -∗
    extraction_spec m runtime receiver op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ narrow_post (indexed_model m) runtime receiver op p x w }}.
  Proof.
    intros Hd. apply wp_compatible_client. intros _ Hnone. congruence.
  Qed.
End Clients.
