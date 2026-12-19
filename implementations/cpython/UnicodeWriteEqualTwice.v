From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CPython Require Import ASCIIMask UnicodeClass UnicodeMaximum UnicodeModifiable
  UnicodeWriteFrame UnicodeWrite UnicodeMutable UnicodeStored UnicodeEqual UnicodeEqualClients
  UnicodeMutableEqual UnicodeWriteEqual UnicodeWriteEqualPair.
From SnakeEyes.Examples.WriteEqual Require Import Code Body.

Local Open Scope Z_scope.

Lemma cold_pair_encoded c ch :
  class_ascii c = false -> 128 ≤ ch -> surrogate ch = false ->
  stored_utf8 (class_storage c) None [ch;98] (utf8_char ch ++ [98]) = 1.
Proof.
  intros Hc Hch Hsurrogate.
  have Hhigh : existsb (fun n => 127 <? n) [ch; 98] = true.
  { change ((127 <? ch) || false = true). rewrite Bool.orb_false_r Z.ltb_lt. lia. }
  have -> : stored_utf8 (class_storage c) None [ch;98] (utf8_char ch ++ [98]) =
      uncached_equal [ch;98] (utf8_char ch ++ [98]) by destruct c.
  rewrite (uncached_non_ascii _ _ Hhigh) /equal_utf8.
  have -> : existsb surrogate [ch;98] = false by rewrite /= Hsurrogate.
  change (same_text (utf8_char ch ++ [98]) (utf8_char ch ++ [98]) = 1).
  rewrite /same_text. by match goal with |- (if ?d then _ else _) = _ => destruct d end.
Qed.

Section Twice.
  Context `{!refinedcG Σ}.

  Definition compare_twice p t c flags client store cv q nv β bs a δ ab :=
    (WP unicode_write store p (i2v 1 i64) (i2v 98 u32) {{ r,
      ⌜val_to_Z r i32 = Some 0⌝ ∗
      WP write_equal client p (i2v 0 i64) cv q nv {{ v,
        ⌜val_to_Z v i32 = Some 1⌝ ∗ q ↦{β} scan_bytes bs ∗
        WP write_equal client p (i2v 0 i64) (i2v 97 u32) a (i2v 2 i64) {{ u,
          ⌜val_to_Z u i32 = Some 0⌝ ∗
          mutable_text p t c flags [Some 97;Some 98] ∗
          private_cache p c None ∗ a ↦{δ} scan_bytes ab }} }} }})%I.

  (* Compare the UTF-8 encoding of the completed pair, then erase the
     only non-ASCII character and compare against the literal "ab". *)
  Lemma wp_write_equal_twice client store equal writer m links e views data
      p cv q nv ch c flags β bs a δ ab :
    class_ascii c = false -> val_to_Z cv u32 = Some ch -> 128 ≤ ch ≤ class_limit c ->
    surrogate ch = false -> byte_val <$> bs = utf8_char ch ++ [98] ->
    val_to_Z nv i64 = Some (character_count (byte_val <$> bs)) ->
    byte_val <$> ab = [97;98] ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_entries writer m links store c -∗
    ue_models equal e -∗ private_entries e views data c -∗ ue_readers e -∗
    mutable_text p (mo_base m) c flags [None; None] -∗ private_cache p c None -∗
    q ↦{β} scan_bytes bs -∗ a ↦{δ} scan_bytes ab -∗
    compare_twice p (mo_base m) c flags client store cv q nv β bs a δ ab.
  Proof.
    iIntros (Hc Hch [Hlo Hwidth] Hsurrogate Hbs Hn Hab)
      "#Hfn #Hwrite #Hequal #Hentries #Hread Hrow Hcache Hbytes Hab".
    iPoseProof (wp_write_equal_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hch Hwidth Hn
      with "Hfn Hwrite Hequal Hentries Hread Hrow Hcache Hbytes") as "Hcall".
    rewrite /compare_twice. iApply (wp_wand with "Hcall"). iIntros (r) "[$ Hcall]".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hrow & Hcache & $)".
    rewrite Hbs (cold_pair_encoded c ch Hc Hlo Hsurrogate) in Hv. iSplit; first done.
    iPoseProof (wp_write_equal_filled client store equal writer m links e views data
      p (i2v 0 i64) (i2v 97 u32) a (i2v 2 i64) 0 97 c flags [Some ch;Some 98] [97;98] None δ ab
      Hc ltac:(done) ltac:(done) ltac:(by rewrite Hab) ltac:(done) ltac:(by destruct c)
      ltac:(done) ltac:(by repeat constructor)
      with "Hfn Hwrite Hequal Hentries Hread Hrow Hcache Hab") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "(%Hu & $ & $ & $)".
    rewrite Hab in Hu. by destruct c.
  Qed.
End Twice.
