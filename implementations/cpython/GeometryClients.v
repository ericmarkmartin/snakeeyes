From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Binary BufferLayout.
From SnakeEyes.CPython Require Import GeometryCode BufferStrides BufferPointer Contiguous.
From SnakeEyes.Examples.BufferLayout Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ}.

  Corollary wp_strides_client client api :
    fntbl_entry client (impl_client_strides api) -∗
    fntbl_entry api impl_PyBuffer_FillContiguousStrides -∗ strides_api client.
  Proof.
    iIntros "Hclient Hapi". iApply (wp_strides with "Hclient").
    by iApply (wp_PyBuffer_FillContiguousStrides with "Hapi").
  Qed.

  Corollary wp_contiguous_client client api c f :
    fntbl_entry client (impl_client_contiguous api) -∗
    fntbl_entry api (impl_PyBuffer_IsContiguous c f) -∗
    fntbl_entry c impl__IsCContiguous -∗ fntbl_entry f impl__IsFortranContiguous -∗
    contiguous_api client.
  Proof.
    iIntros "Hclient Hapi Hc Hf". iApply (wp_contiguous with "Hclient").
    by iApply (wp_PyBuffer_IsContiguous with "Hapi Hc Hf").
  Qed.

  Corollary wp_pointer_client client api :
    fntbl_entry client (impl_client_pointer api) -∗
    fntbl_entry api impl_PyBuffer_GetPointer -∗ pointer_api client.
  Proof.
    iIntros "Hclient Hapi". iApply (wp_pointer with "Hclient").
    by iApply (wp_PyBuffer_GetPointer with "Hapi").
  Qed.

  Corollary wp_read_client client api p q g base indices target (b : byte) f k frac :
    valid_indices (max_int ssize_t) g indices ->
    fntbl_entry client (impl_client_read api) -∗ fntbl_entry api impl_PyBuffer_GetPointer -∗
    geometry_fields p base g -∗ numbers f q indices -∗ walk k base (moves g indices) target -∗
    target ↦{frac} [MByte b None] -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v u8 = Some (byte_val b)⌝ ∗ geometry_fields p base g ∗ numbers f q indices ∗
      walk k base (moves g indices) target ∗ target ↦{frac} [MByte b None] }}.
  Proof.
    iIntros (Hidx) "Hclient Hapi".
    iApply (wp_read _ _ _ _ _ _ _ _ _ _ _ _ Hidx with "Hclient").
    by iApply (wp_PyBuffer_GetPointer with "Hapi").
  Qed.

  Local Notation reversed := (Geometry 12 1 2 (Some [3;4]) (Some [-4;1]) None).

  Corollary wp_reversed_client client api p q base (b : byte) f frac :
    fntbl_entry client (impl_client_read api) -∗ fntbl_entry api impl_PyBuffer_GetPointer -∗
    geometry_fields p base reversed -∗ numbers f q [1;2] -∗
    loc_in_bounds base 0 -∗ loc_in_bounds (base +ₗ -4) 0 -∗
    loc_in_bounds (base +ₗ -2) 0 -∗ (base +ₗ -2) ↦{frac} [MByte b None] -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v u8 = Some (byte_val b)⌝ ∗ geometry_fields p base reversed ∗
      numbers f q [1;2] ∗ (base +ₗ -2) ↦{frac} [MByte b None] }}.
  Proof.
    iIntros "Hclient Hapi". iApply (wp_reversed with "Hclient").
    by iApply (wp_PyBuffer_GetPointer with "Hapi").
  Qed.
End Clients.
