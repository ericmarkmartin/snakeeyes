From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary Stack Text Branch StringBuffers.
From SnakeEyes.CPython Require Import NamedLocals TruthOps ASCIIMask MemCompare CStringLength
  UnicodeJoinSource UnicodeJoinText UnicodeUTF8EqualCode UnicodeEqualFrame UnicodeEqualView
  UnicodeEqualStart UnicodeEqualEntry.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Wrapper.
  Context `{!refinedcG Σ}.

  (* strlen returns size_t. The implicit conversion to Py_ssize_t
     needs a separate bound, even when each byte is readable. *)
  Lemma wp_ue_wrapper api sized strlen p (q : loc) β bs (Φ : val -> iProp Σ) :
    q.2 ≠ 0 -> byte0 ∉ bs -> Z.of_nat (length bs) ∈ i64 ->
    fntbl_entry api (impl_PyUnicode_EqualToUTF8 sized strlen) -∗ strlen_bytes strlen -∗
    q ↦{β} terminated bs -∗
    (∀ i, ⌜val_to_Z i i64 = Some (character_count (byte_val <$> bs))⌝ -∗
      q ↦{β} terminated bs -∗ WP sized_expr sized (p,q,i) {{ Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros (Hq Hclean Hfit) "Hapi #Hstrlen Hstr Hnext".
    iApply (wp_named_pair _ "unicode" "str" with "Hapi"); [done|by constructor|].
    iIntros (a b f Ha Hb) "Ha Hb Hstack". ue_go. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply wp_operand. iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "(Hstrlen [] Hstr)"); first done.
    iIntros (v) "[%Hv Hstr]". iApply (wp_integer_cast _ _ _ _ _ Hv Hfit).
    iIntros (i Hi). iApply (wp_wand with "(Hnext [] Hstr)").
    { by rewrite /character_count length_fmap. }
    iIntros (r) "Hr". iApply wps_return. iFrame "Hstack Hr".
    iSplitL "Ha"; by iApply forget_pointer.
  Qed.

  Definition ue_terminated p x s saved q β bs v :=
    (⌜val_to_Z v i32 = Some (ue_result x saved s (byte_val <$> bs))⌝ ∗
      uj_source p x ∗ ue_cache p x saved ∗ q ↦{β} terminated bs)%I.

  Lemma wp_ue_terminated api sized strlen e views data p x s saved (q : loc) β bs :
    uj_text x s -> q.2 ≠ 0 -> byte0 ∉ bs -> Z.of_nat (length bs) ∈ i64 ->
    fntbl_entry api (impl_PyUnicode_EqualToUTF8 sized strlen) -∗ strlen_bytes strlen -∗
    fntbl_entry sized (ue_body e) -∗ ue_entries e views data x -∗
    ue_services e p x s saved q β bs -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} terminated bs -∗
    WP call_pair api p q {{ ue_terminated p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hq Hclean Hfit) "Hapi Hstrlen Hsized Hentries Hservices Hs Hcache Hstr".
    iApply (wp_ue_wrapper _ _ _ _ _ _ _ _ Hq Hclean Hfit with "Hapi Hstrlen Hstr").
    iIntros (i Hi) "Hstr".
    iEval (rewrite /terminated fmap_app heap_mapsto_app) in "Hstr".
    iDestruct "Hstr" as "[Hprefix Hend]".
    iPoseProof (wp_ue_entry _ _ _ _ _ _ _ _ _ _ _ _ Hx Hi with
      "Hsized Hentries Hservices Hs Hcache Hprefix") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hs & Hcache & Hprefix)".
    rewrite /ue_terminated /terminated fmap_app heap_mapsto_app. by iFrame.
  Qed.

  Theorem wp_PyUnicode_EqualToUTF8_quick api sized strlen e views data p x s saved (q : loc) β bs :
    uj_text x s -> q.2 ≠ 0 -> byte0 ∉ bs -> Z.of_nat (length bs) ∈ i64 ->
    ue_quick x saved s (byte_val <$> bs) ->
    fntbl_entry api (impl_PyUnicode_EqualToUTF8 sized strlen) -∗ strlen_bytes strlen -∗
    fntbl_entry sized (ue_body e) -∗ ue_entries e views data x -∗ mem_compare (ue_memcmp e) -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} terminated bs -∗
    WP call_pair api p q {{ ue_terminated p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hq Hclean Hfit Hquick) "Hapi Hstrlen Hsized Hentries Hcmp Hs Hcache Hstr".
    iApply (wp_ue_terminated _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hq Hclean Hfit with
      "Hapi Hstrlen Hsized Hentries [Hcmp] Hs Hcache Hstr").
    by iApply ue_quick_services.
  Qed.
End Wrapper.
