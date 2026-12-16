From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack StatefulDecode CString.
From SnakeEyes.CPython Require Import UTF8Frame UTF8Count UTF8Start UTF8Head UnicodeDecode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Single.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The cached character path reads the octet twice, once to select
     the branch and again after the optional count write. *)
  Theorem wp_utf8_char e api p iv errors out saved b Φ :
    val_to_Z iv i64 = Some 1 -> b < 128 ->
    fntbl_entry api (utf8_body e) -∗ byte_buffer p [b] -∗ count_slot out saved -∗
    (∀ v, ⌜val_to_Z v u8 = Some b⌝ -∗ byte_buffer p [b] -∗
      count_post out saved (full_count saved 1) -∗
      WP Call (Val (uw_char e)) [Val v] {{ Φ }}) -∗
    WP utf8_core api p iv errors out {{ Φ }}.
  Proof.
    iIntros (Hi Hb) "Hfn Hbyte Hslot Hnext".
    iApply (wp_utf8_frame _ _ _ _ _ _ _ _ Hi with "Hfn"). iIntros (f Hl) "Ha Hlocals".
    iApply (wps_utf8_start _ _ _ _ _ _ _ Hl Hi with "Ha"). iIntros "Ha".
    iApply (wps_utf8_single _ _ _ _ _ _ _ Hl Hi with "Ha Hbyte").
    iIntros "(Hs & Hn & Hout) Hbyte". rewrite decide_True; last done.
    have Hout := proj2 (proj2 Hl).
    iAssert (uf_consumed f ↦ val_of_loc out -∗ count_post out saved (full_count saved 1) -∗
      WPs Goto "#65" {{ utf8_blocks e f, uf_post f Φ }})%I
      with "[Hs Hn Hbyte Hlocals Hnext]" as "Hdone".
    { iIntros "Hout Hslot". utf8_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_first_octet _ _ _ _ (proj1 Hl) with "Hs Hbyte"). iIntros (v Hv) "Hs Hbyte".
      iApply (wp_wand with "(Hnext [//] Hbyte Hslot)"). iIntros (r) "HΦ".
      iApply wps_return. by iApply (uf_close _ _ _ _ _ _ _ Hl Hi
        with "[$Hs $Hn $Hout] Hlocals HΦ"). }
    utf8_jump. iApply (wps_count_guard _ _ _ _ _ _ _ _ Hout with "Hout Hslot").
    iIntros "Hout Hslot". destruct saved as [old|].
    - utf8_jump. wps_bind. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      wps_bind. iApply (wp_ptr_local _ _ _ Hout with "Hout"). iIntros "Hout".
      iApply (wps_count_write _ _ _ _ _ 1 with "Hslot"); first done. by iApply "Hdone".
    - utf8_jump. by iApply ("Hdone" with "Hout Hslot").
  Qed.

  (* A non-ASCII single byte follows the ordinary allocation path, just
     like every longer input. The shared continuation starts at block 2. *)
  Theorem wp_utf8_uncached e api p iv errors out data Φ :
    val_to_Z iv i64 = Some (character_count data) ->
    data ≠ [] -> (∀ b, data = [b] -> 128 ≤ b) ->
    fntbl_entry api (utf8_body e) -∗ byte_buffer p data -∗
    (∀ f, ⌜uf_layout f⌝ -∗ uf_inputs f p iv out -∗ uf_locals f -∗ byte_buffer p data -∗
      WPs Goto "#2" {{ utf8_blocks e f, uf_post f Φ }}) -∗
    WP utf8_core api p iv errors out {{ Φ }}.
  Proof.
    iIntros (Hi Hne Hsingle) "Hfn Hdata Hnext".
    destruct data as [|b rest]; first done.
    iApply (wp_utf8_frame _ _ _ _ _ _ _ _ Hi with "Hfn"). iIntros (f Hl) "Ha Hlocals".
    iApply (wps_utf8_start _ _ _ _ _ _ _ Hl Hi with "Ha"). iIntros "Ha".
    destruct rest as [|c rest].
    - iApply (wps_utf8_single _ _ _ _ _ _ _ Hl Hi with "Ha Hdata"). iIntros "Ha Hdata".
      rewrite decide_False; last by specialize (Hsingle b eq_refl); lia.
      by iApply ("Hnext" with "[] Ha Hlocals Hdata").
    - iApply (wps_utf8_many _ _ _ _ _ _ _ Hl Hi with "Ha");
        first by rewrite /character_count /=; lia.
      iIntros "Ha". by iApply ("Hnext" with "[] Ha Hlocals Hdata").
  Qed.
End Single.
