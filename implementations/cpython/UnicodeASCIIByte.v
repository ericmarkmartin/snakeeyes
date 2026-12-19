From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary StringBuffers Stack Branch.
From SnakeEyes.CPython Require Import Fields Payload PayloadCall ReserveCells IntegerCell IntegerMinimum
  TruthOps UCS4Widen UnicodeClass UnicodeUnit UnicodeOrder UnicodeJoinProbe UnicodeJoinSource
  UnicodeJoinText CStringLength MemCompare UnicodeASCIIFrame UnicodeASCIICall.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Bytes.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  (* The length comes from a signed Python header and is nonnegative.
     The right length and the common length are native size_t values. *)
  Lemma wps_uca_byte e a b f p x s (q : loc) β bs Φ :
    class_width (ui_class x) = ByteWidth -> uj_text x s -> q.2 ≠ 0 -> byte0 ∉ bs ->
    reads_ptr (uj_source p x) (call_ptr (uca_data e) p) (ui_payload p x) -∗
    reads_size (uj_source p x) (call_ptr (uca_length e) p) (character_count s) -∗
    strlen_bytes (uca_strlen e) -∗ mem_compare (uca_memcmp e) -∗
    pointer_word a p -∗ pointer_word b q -∗ uca_byte_slots f -∗
    uj_source p x -∗ q ↦{β} terminated bs -∗
    (pointer_word a p -∗ pointer_word b q -∗ uca_byte_slots f -∗
      uj_source p x -∗ q ↦{β} terminated bs -∗
      Φ (i2v (compare_text s (byte_val <$> bs)) i32)) -∗
    WPs Goto "#1" {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hwidth Hx Hq Hclean) "#Hdata #Hlength #Hstrlen #Hcmp Ha Hb".
    iIntros "(Hd & Hn & Hm & Hlen & Hz) Hs Hstr Hnext".
    iPoseProof (read_payload_word a with "Hdata") as "#Hr".
    iPoseProof (read_cast with "Hr") as "#Hr1". iPoseProof (read_cast with "Hr1") as "#Hr2".
    iPoseProof (read_uj_value _ _ a with "Hlength") as "#Hlen1".
    uca_go. wps_bind. iApply ("Hr2" with "[$Ha $Hs]"). iIntros "[Ha Hs]".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind. iApply wp_operand.
    iApply ("Hlen1" with "[$Ha $Hs]"). iIntros (u Hu) "[Ha Hs]".
    iApply (wp_integer_cast _ _ _ _ _ Hu).
    { have Hmax := val_to_Z_in_range _ _ _ Hu.
      change (-2^63 ≤ character_count s ≤ 2^63-1) in Hmax.
      change (0 ≤ character_count s ≤ 2^64-1). rewrite /character_count in Hmax *. lia. }
    iIntros (v Hv). iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hn"). iIntros "Hn".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_wand with "(Hstrlen [] Hstr)"); first done.
    iIntros (w) "[%Hw Hstr]". iApply (wps_set_integer _ _ _ _ _ _ _ Hw with "Hm"). iIntros "Hm".
    wps_bind. iApply (wp_field_minimum with "Hn Hm"). iIntros (r Hr) "Hn Hm".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hr with "Hlen"). iIntros "Hlen".
    iApply (wps_uca_lib _ _ _ _ _ _ _ _ _ _ _ Hwidth Hx
      with "Hcmp Hb [$Hd] [$Hn $Hm] Hlen Hz Hs Hstr"); first done.
    iIntros "Hb Hslots Hs Hstr". by iApply ("Hnext" with "Ha Hb Hslots Hs Hstr").
  Qed.
End Bytes.
