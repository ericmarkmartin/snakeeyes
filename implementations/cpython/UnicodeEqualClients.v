From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary Forward Text StringBuffers.
From SnakeEyes.CPython Require Import ASCIIMask UnicodeJoinSource UnicodeJoinText
  MemCompareModel MemCompareEntry CStringModel UnicodeUTF8EqualCode UnicodeEqualFrame
  UnicodeEqualView UnicodeEqualStart UnicodeEqualEntry UnicodeEqualWrapper.
From SnakeEyes.Examples.Text Require Import Code.

Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.

  Definition ue_models api e :=
    (fntbl_entry api (ue_body e) ∗ fntbl_entry (ue_memcmp e) memcmp_body)%I.

  Definition ue_wrapped api sized strlen :=
    (fntbl_entry api (impl_PyUnicode_EqualToUTF8 sized strlen) ∗
      fntbl_entry strlen strlen_body)%I.

  Lemma wp_ue_sized_forward client api p q i n (Φ : val -> iProp Σ) :
    val_to_Z i i64 = Some n ->
    fntbl_entry client (impl_client_equal_size api) -∗
    WP sized_expr api (p,q,i) {{ Φ }} -∗ WP sized_expr client (p,q,i) {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hnext".
    iApply (wp_forward [("obj", PtrOp); ("str", PtrOp); ("size", IntOp ssize_t)]
      client api [val_of_loc p; val_of_loc q; i] with "Hfn"); [check_forwarder|check_arguments|done].
  Qed.

  Theorem wp_client_equal_size_quick client api e views data p x s saved q β bs i :
    uj_text x s -> val_to_Z i i64 = Some (character_count (byte_val <$> bs)) ->
    ue_quick x saved s (byte_val <$> bs) ->
    fntbl_entry client (impl_client_equal_size api) -∗ ue_models api e -∗
    ue_entries e views data x -∗ uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    WP sized_expr client (p,q,i) {{ ue_return p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hi Hquick) "Hclient [Hapi Hcmp] Hentries Hs Hcache Hstr".
    iApply (wp_ue_sized_forward _ _ _ _ _ _ _ Hi with "Hclient").
    iApply (wp_PyUnicode_EqualToUTF8AndSize_quick _ _ _ _ _ _ _ _ _ _ _ _ Hx Hi Hquick with
      "Hapi Hentries [Hcmp] Hs Hcache Hstr").
    by iApply wp_memcmp.
  Qed.

  Theorem wp_client_equal_utf8_quick client api sized strlen e views data p x s saved (q : loc) β bs :
    uj_text x s -> q.2 ≠ 0 -> byte0 ∉ bs -> Z.of_nat (length bs) ∈ i64 ->
    ue_quick x saved s (byte_val <$> bs) ->
    fntbl_entry client (impl_client_equal_utf8 api) -∗ ue_wrapped api sized strlen -∗
    ue_models sized e -∗ ue_entries e views data x -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} terminated bs -∗
    WP call_pair client p q {{ ue_terminated p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hq Hclean Hfit Hquick) "Hclient [Hapi Hlen] [Hsized Hcmp] Hentries Hs Hcache Hstr".
    iApply (wp_forward_pair with "Hclient").
    iApply (wp_PyUnicode_EqualToUTF8_quick _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hq Hclean Hfit Hquick
      with "Hapi [Hlen] Hsized Hentries [Hcmp] Hs Hcache Hstr").
    - by iApply wp_strlen.
    - by iApply wp_memcmp.
  Qed.
End Clients.
