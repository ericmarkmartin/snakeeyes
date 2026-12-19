From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary Text StringBuffers.
From SnakeEyes.CPython Require Import ASCIIMask MemCompare CStringLength UnicodeClass
  UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan UnicodeSourceAccess UnicodeIndexedSource
  UnicodeUTF8EqualCode UnicodeEqualFrame UnicodeEqualView UnicodeEqualStart UnicodeEqualEntry
  UnicodeEqualWrapper UnicodeEqualScan.
Require SnakeEyes.CPython.UnicodeReadCode.

Local Open Scope Z_scope.

Section Equality.
  Context `{!refinedcG Σ}.

  Definition ue_readers e :=
    (fntbl_entry (ue_read e) UnicodeReadCode.impl_PyUnicode_READ ∗
      fntbl_entry (ue_surrogate e) impl_Py_UNICODE_IS_SURROGATE)%I.

  Lemma ue_verified e views data p x s saved q β bs :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    ue_entries e views data x -∗ ue_readers e -∗ mem_compare (ue_memcmp e) -∗
    ue_services e p x s saved q β bs.
  Proof.
    iIntros (Hx Hd) "(_ & _ & #Hkind & #Hdata & _) [#Hread #Hfn] Hcmp".
    rewrite /ue_services. destruct (class_ascii (ui_class x)); first done.
    destruct saved; first done. iApply (ue_scan with "[] [] Hfn").
    - exact (uj_valid _ _ (proj1 (proj2 Hx))).
    - by iApply (unicode_access_source with "Hkind Hdata").
    - by iApply (unicode_indexed_source _ _ _ _ Hx Hd with "Hread").
  Qed.

  Theorem wp_PyUnicode_EqualToUTF8AndSize api e views data p x s saved q β bs i :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    val_to_Z i i64 = Some (character_count (byte_val <$> bs)) ->
    fntbl_entry api (ue_body e) -∗ ue_entries e views data x -∗
    ue_readers e -∗ mem_compare (ue_memcmp e) -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} scan_bytes bs -∗
    WP sized_expr api (p,q,i) {{ ue_return p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hd Hi) "Hapi #Hentries Hread Hcmp Hs Hcache Hstr".
    iApply (wp_ue_entry _ _ _ _ _ _ _ _ _ _ _ _ Hx Hi with
      "Hapi Hentries [Hread Hcmp] Hs Hcache Hstr").
    by iApply (ue_verified _ _ _ _ _ _ _ _ _ _ Hx Hd with "Hentries Hread Hcmp").
  Qed.

  Theorem wp_PyUnicode_EqualToUTF8 api sized strlen e views data p x s saved (q : loc) β bs :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    q.2 ≠ 0 -> byte0 ∉ bs -> Z.of_nat (length bs) ∈ i64 ->
    fntbl_entry api (impl_PyUnicode_EqualToUTF8 sized strlen) -∗ strlen_bytes strlen -∗
    fntbl_entry sized (ue_body e) -∗ ue_entries e views data x -∗
    ue_readers e -∗ mem_compare (ue_memcmp e) -∗
    uj_source p x -∗ ue_cache p x saved -∗ q ↦{β} terminated bs -∗
    WP call_pair api p q {{ ue_terminated p x s saved q β bs }}.
  Proof.
    iIntros (Hx Hd Hq Hclean Hfit) "Hapi Hstrlen Hsized #Hentries Hread Hcmp Hs Hcache Hstr".
    iApply (wp_ue_terminated _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hq Hclean Hfit with
      "Hapi Hstrlen Hsized Hentries [Hread Hcmp] Hs Hcache Hstr").
    by iApply (ue_verified _ _ _ _ _ _ _ _ _ _ Hx Hd with "Hentries Hread Hcmp").
  Qed.
End Equality.
