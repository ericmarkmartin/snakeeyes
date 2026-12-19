From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary Text StringBuffers.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan
  UnicodeASCIIFrame UnicodeASCIIOrder UnicodeASCII UnicodeASCIICompareApi.
From SnakeEyes.Examples.Text Require Import Code Proof.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.

  Theorem wp_client_compare_ascii_storage client api e links p x s (q : loc) β bs :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    q.2 ≠ 0 -> byte0 ∉ bs -> Forall (λ b, byte_val b < 128) bs ->
    fntbl_entry client (impl_client_compare_ascii api) -∗ fntbl_entry api (uca_body e) -∗
    uca_entries e links x -∗ uca_services e x -∗
    uj_source p x -∗ uca_last p x -∗ q ↦{β} terminated bs -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v i32 = Some (uca_result (class_width (ui_class x)) s (byte_val <$> bs))⌝ ∗
      uj_source p x ∗ uca_last p x ∗ q ↦{β} terminated bs }}.
  Proof.
    iIntros (Hx Hlayout Hq Hclean Hascii) "Hclient Hapi Hentries Hlib Hs Hend Hstr".
    iApply (wp_forward_pair with "Hclient").
    by iApply (wp_PyUnicode_CompareWithASCIIString _ _ _ _ _ _ _ _ _
      Hx Hlayout Hq Hclean Hascii with "Hapi Hentries Hlib Hs Hend Hstr").
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_client_compare_ascii client api e links :
    fntbl_entry client (impl_client_compare_ascii api) -∗ uca_program api e -∗
    uca_inputs model runtime receiver e links -∗ bytes_spec model runtime receiver CompareASCII client.
  Proof.
    iIntros "Hclient Hapi Hinputs". iApply (wp_bytes _ _ _ CompareASCII _ _ with "Hclient").
    by iApply (wp_ascii_compare_api with "Hapi Hinputs").
  Qed.
End Clients.
