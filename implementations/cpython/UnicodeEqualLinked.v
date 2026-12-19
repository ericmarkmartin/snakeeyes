From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary Forward Text StringBuffers.
From SnakeEyes.CPython Require Import ASCIIMask UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan
  MemCompareModel MemCompareEntry CStringModel UnicodeUTF8EqualCode UnicodeEqualFrame
  UnicodeEqualView UnicodeEqualStart UnicodeEqualEntry UnicodeEqualWrapper UnicodeEqual UnicodeEqualClients.
From SnakeEyes.Examples.Text Require Import Code.

Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.

  Theorem wp_client_equal_size client api e views data p x s saved q β bs i :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    val_to_Z i i64 = Some (character_count (byte_val <$> bs)) ->
    fntbl_entry client (impl_client_equal_size api) -∗ ue_models api e -∗
    ue_entries e views data x -∗ ue_readers e -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    WP sized_expr client (p,q,i) {{ ue_return p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hd Hi) "Hclient [Hapi Hcmp] Hentries Hread Hs Hcache Hstr".
    iApply (wp_ue_sized_forward _ _ _ _ _ _ _ Hi with "Hclient").
    iApply (wp_PyUnicode_EqualToUTF8AndSize _ _ _ _ _ _ _ _ _ _ _ _ Hx Hd Hi with
      "Hapi Hentries Hread [Hcmp] Hs Hcache Hstr").
    by iApply wp_memcmp.
  Qed.

  Theorem wp_client_equal_utf8 client api sized strlen e views data p x s saved (q : loc) β bs :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    q.2 ≠ 0 -> byte0 ∉ bs -> Z.of_nat (length bs) ∈ i64 ->
    fntbl_entry client (impl_client_equal_utf8 api) -∗ ue_wrapped api sized strlen -∗
    ue_models sized e -∗ ue_entries e views data x -∗ ue_readers e -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} terminated bs -∗
    WP call_pair client p q {{ ue_terminated p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hd Hq Hclean Hfit) "Hclient [Hapi Hlen] [Hsized Hcmp] Hentries Hread Hs Hcache Hstr".
    iApply (wp_forward_pair with "Hclient").
    iApply (wp_PyUnicode_EqualToUTF8 _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hd Hq Hclean Hfit
      with "Hapi [Hlen] Hsized Hentries Hread [Hcmp] Hs Hcache Hstr").
    - by iApply wp_strlen.
    - by iApply wp_memcmp.
  Qed.
End Clients.
