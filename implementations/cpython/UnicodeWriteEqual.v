From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text StoredText.
From SnakeEyes.CPython Require Import ASCIIMask IndexBounds UnicodeClass UnicodeMaximum UnicodeModifiable
  UnicodeWriteFrame UnicodeWrite UnicodeMutable UnicodeStored UnicodeEqual UnicodeEqualClients
  UnicodeMutableEqual.
From SnakeEyes.Examples.WriteEqual Require Import Code Body Api.

Local Open Scope Z_scope.

Lemma replace_codepoint (s : text) i ch c :
  valid_text s -> 0 ≤ ch -> ch ≤ class_limit c -> valid_text (replace_at s i ch).
Proof.
  intros Hs Hlo Hhi. rewrite /valid_text /replace_at. apply Forall_app.
  split; first by apply Forall_take. constructor; last by apply Forall_drop.
  have Hbound : class_limit c ≤ 1114111 by destruct c. rewrite /codepoint. lia.
Qed.

Section Linked.
  Context `{!refinedcG Σ}.

  (* Start from the builder's actual cells. The writer can fill the
     last missing unit or replace a previously initialized character.
     Nothing requires the new maximum to determine the storage class. *)
  Theorem wp_write_equal_filled client store equal writer m links e views data
      p iv cv q nv i ch c flags old s saved β bs :
    class_ascii c = false -> val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    val_to_Z nv i64 = Some (character_count (byte_val <$> bs)) ->
    in_range i (Z.of_nat (length old)) = true -> ch ≤ class_limit c ->
    replace_at old i (Some ch) = map Some s -> valid_text s ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_entries writer m links store c -∗
    ue_models equal e -∗ private_entries e views data c -∗ ue_readers e -∗
    mutable_text p (mo_base m) c flags old -∗ private_cache p c saved -∗ q ↦{β} scan_bytes bs -∗
    WP write_equal client p iv cv q nv {{ v,
      ⌜val_to_Z v i32 = Some (stored_utf8 (class_storage c) saved s (byte_val <$> bs))⌝ ∗
      mutable_text p (mo_base m) c flags (map Some s) ∗ private_cache p c saved ∗
      q ↦{β} scan_bytes bs }}.
  Proof.
    iIntros (Hc Hi Hch Hn Hin Hwidth Hfull Hvalid)
      "Hfn Hwrite Hequal Hentries Hread Hrow Hcache Hbytes".
    iApply (wp_write_equal _ _ _ _ _ _ _ _ _ _ _ _ Hi Hch Hn with "Hfn").
    iPoseProof (wp_write_mutable _ _ _ _ _ _ _ _ _ _ _ _ Hi Hch Hin Hwidth
      with "Hwrite Hrow") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv Hrow]".
    iLeft. iSplit; first done. iEval (rewrite Hfull) in "Hrow".
    by iApply (wp_equal_mutable _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hvalid Hn
      with "Hequal Hentries Hread Hrow Hcache Hbytes").
  Qed.

  Theorem wp_write_equal_row client store equal writer m links e views data
      p iv cv q nv i ch c flags s saved β bs :
    class_ascii c = false -> val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch ->
    val_to_Z nv i64 = Some (character_count (byte_val <$> bs)) ->
    in_range i (character_count s) = true -> ch ≤ class_limit c -> valid_text s ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_entries writer m links store c -∗
    ue_models equal e -∗ private_entries e views data c -∗ ue_readers e -∗
    mutable_text p (mo_base m) c flags (map Some s) -∗ private_cache p c saved -∗
    q ↦{β} scan_bytes bs -∗
    WP write_equal client p iv cv q nv {{ v,
      ⌜val_to_Z v i32 = Some
        (stored_utf8 (class_storage c) saved (replace_at s i ch) (byte_val <$> bs))⌝ ∗
      mutable_text p (mo_base m) c flags (map Some (replace_at s i ch)) ∗
      private_cache p c saved ∗ q ↦{β} scan_bytes bs }}.
  Proof.
    intros Hc Hi Hch Hn Hin Hwidth Hvalid.
    apply wp_write_equal_filled with (i := i) (ch := ch); try done.
    - by rewrite length_map.
    - apply replace_initialized.
    - by apply (replace_codepoint _ _ _ c Hvalid (proj1 (val_to_Z_in_range _ _ _ Hch)) Hwidth).
  Qed.
End Linked.
