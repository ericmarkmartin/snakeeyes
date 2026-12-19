From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask MemCompareEntry UnicodeClass UnicodeRecord UnicodeMutable
  UnicodeCellsRaw UnicodeStored UnicodeJoinSource UnicodeSourceAccess UnicodeMutableSource
  UnicodeEqualFrame UnicodeEqualView UnicodeEqualStart UnicodeEqualEntry UnicodeEqualScan
  UnicodeEqual UnicodeEqualClients UTF8ViewFields.

Local Open Scope Z_scope.

Section Equal.
  Context `{!refinedcG Σ}.

  (* Getter functions and cache fields depend on the storage class.
     They do not depend on any individual unit in the payload. *)
  Definition private_entries e views data c :=
    ue_entries e views data (private_input c [] []).
  Definition private_cache p c saved :=
    ue_cache p (private_input c [] []) saved.

  Lemma private_uncached p c :
    class_ascii c = false ->
    loc_in_bounds p 56 -∗ clear_cache p -∗ private_cache p c None.
  Proof.
    iIntros (Hc) "Hb Hfields". rewrite /private_cache /ue_cache /= Hc.
    iExists 0. by rewrite -view_cache_empty; iFrame.
  Qed.

  Lemma private_services e views data p c s raw saved q β bs :
    class_ascii c = false -> valid_text s ->
    private_entries e views data c -∗ ue_readers e -∗
    fntbl_entry (ue_memcmp e) MemCompareModel.memcmp_body -∗
    readable_units p c 0 s raw -∗
    ue_services e p (private_input c s raw) s saved q β bs.
  Proof.
    intros Hc Hvalid. have Ha : class_ascii (ui_class (private_input c s raw)) = false by done.
    rewrite /ue_services Ha.
    iIntros "(_ & _ & #Hkind & #Hdata & _) [#Hread #Hfn] Hcmp #Hunits".
    destruct saved; first by iApply wp_memcmp.
    iApply (ue_scan with "[] [] Hfn"); first done.
    - by iApply (unicode_access_source _ _ _ p (private_input c s raw) with "Hkind Hdata").
    - by iApply (read_private_units with "Hread Hunits").
  Qed.

  (* The scalar path obtains a reversible loan at the requested
     index. It accepts any byte provenance left by the prior writes. *)
  Theorem wp_equal_mutable api e views data p t c flags s saved q β bs nv :
    class_ascii c = false -> valid_text s ->
    val_to_Z nv i64 = Some (character_count (byte_val <$> bs)) ->
    ue_models api e -∗ private_entries e views data c -∗ ue_readers e -∗
    mutable_text p t c flags (map Some s) -∗ private_cache p c saved -∗ q ↦{β} scan_bytes bs -∗
    WP sized_expr api (p,q,nv) {{ v,
      ⌜val_to_Z v i32 = Some (stored_utf8 (class_storage c) saved s (byte_val <$> bs))⌝ ∗
      mutable_text p t c flags (map Some s) ∗ private_cache p c saved ∗ q ↦{β} scan_bytes bs }}.
  Proof.
    iIntros (Hc Hvalid Hn) "[Hapi Hcmp] #Hentries #Hread Hm Hcache Hbytes".
    iDestruct (mutable_source with "Hm") as (raw) "(Hs & #Hunits & Hback)".
    iPoseProof (private_services _ _ _ _ _ _ _ saved q β bs Hc Hvalid with
      "Hentries Hread Hcmp Hunits") as "Hservices".
    iPoseProof (wp_ue_entry_layout api e views data p (private_input c s raw)
      s saved q β bs nv (private_input_layout _ _ _ Hc) Hn with
        "Hapi Hentries Hservices Hs Hcache Hbytes") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hs & Hcache & Hbytes)".
    iSplit; first done. iFrame "Hcache Hbytes". by iApply "Hback".
  Qed.
End Equal.
