From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Text Binary StringBuffers.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan
  CStringModel MemCompareModel MemCompareEntry UnicodeASCIIFrame UnicodeASCIIOrder
  UnicodeASCII UnicodeASCIICompareApi UnicodeASCIIClients.
Require SnakeEyes.CPython.UnicodeReadCode SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Section Model.
  Context `{!refinedcG Σ}.

  Definition uca_models api e :=
    (fntbl_entry api (uca_body e) ∗ fntbl_entry (uca_strlen e) strlen_body ∗
      fntbl_entry (uca_memcmp e) memcmp_body ∗
      fntbl_entry (uca_read e) UnicodeReadCode.impl_PyUnicode_READ)%I.

  Lemma uca_modeled api e : uca_models api e -∗ uca_program api e.
  Proof.
    iIntros "(Hapi & Hlen & Hcmp & Hread)". iFrame "Hapi Hread".
    iSplitL "Hlen"; [by iApply wp_strlen|by iApply wp_memcmp].
  Qed.

  (* No required semantic service for a comparison of physical rows.
     The storage theorem also describes over-wide inputs containing NUL. *)
  Theorem wp_client_compare_ascii_row client api e links p x s (q : loc) β bs :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    q.2 ≠ 0 -> byte0 ∉ bs -> Forall (λ b, byte_val b < 128) bs ->
    fntbl_entry client (Code.impl_client_compare_ascii api) -∗
    uca_models api e -∗ uca_entries e links x -∗
    uj_source p x -∗ uca_last p x -∗ q ↦{β} terminated bs -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v i32 = Some (uca_result (class_width (ui_class x)) s (byte_val <$> bs))⌝ ∗
      uj_source p x ∗ uca_last p x ∗ q ↦{β} terminated bs }}.
  Proof.
    iIntros (Hx Hlayout Hq Hclean Hascii) "Hclient Hmodels Hentries Hs Hend Hstr".
    iPoseProof (uca_modeled with "Hmodels") as "(Hapi & #Hstrlen & #Hcmp & #Hread)".
    iApply (wp_client_compare_ascii_storage _ _ _ _ _ _ _ _ _ _
      Hx Hlayout Hq Hclean Hascii with "Hclient Hapi Hentries [] Hs Hend Hstr").
    rewrite /uca_services. destruct (uca_byte x); by iFrame "#".
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Corollary wp_client_compare_ascii_modeled client api e links :
    fntbl_entry client (Code.impl_client_compare_ascii api) -∗ uca_models api e -∗
    uca_inputs model runtime receiver e links -∗ bytes_spec model runtime receiver CompareASCII client.
  Proof.
    iIntros "Hclient Hmodels Hinputs".
    iApply (wp_client_compare_ascii with "Hclient [Hmodels] Hinputs"). by iApply uca_modeled.
  Qed.
End Model.
