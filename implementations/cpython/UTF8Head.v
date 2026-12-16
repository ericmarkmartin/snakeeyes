From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack CString Branch IntBranch.
From SnakeEyes.CPython Require Import UTF8Frame TruthOps ShortCircuit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition first_octet (slot : loc) :=
  UnOp (CastOp (IntOp u8)) (IntOp u8)
    (use{IntOp u8} ((!{PtrOp} (Val slot)) at_offset{it_layout u8, PtrOp, IntOp i32}
      (i2v 0 i32)))%E.

Section Head.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_first_octet slot p b Φ :
    has_layout_loc slot void* ->
    slot ↦ val_of_loc p -∗ byte_buffer p [b] -∗
    (∀ v, ⌜val_to_Z v u8 = Some b⌝ -∗ slot ↦ val_of_loc p -∗ byte_buffer p [b] -∗ Φ v) -∗
    WP first_octet slot {{ Φ }}.
  Proof.
    iIntros (Hslot) "Hslot Hbyte Hnext".
    iDestruct "Hbyte" as (bs [Hnz Hbs]) "Hbyte".
    destruct bs as [|x [|? ?]]; try discriminate. injection Hbs as <-.
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbyte") as "#Hbound".
    rewrite /first_octet. iApply wp_operand. wp_bind.
    iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot". wp_bind.
    iApply (wp_ptr_offset _ _ p _ _ 0); [apply val_to_of_loc|done| |].
    { by rewrite offset_loc_0. }
    iNext. rewrite offset_loc_0.
    iApply (wp_deref with "Hbyte"); [by right|apply val_to_of_loc|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "Hbyte".
    have Hb : val_to_Z [MByte x None] u8 = Some (byte_val x) by done.
    rewrite (mem_cast_id_int _ _ _ Hb).
    iApply (wp_integer_cast _ _ _ _ _ Hb); first exact (val_to_Z_in_range _ _ _ Hb).
    iIntros (v Hv). iApply ("Hnext" $! v with "[//] Hslot"). iExists [x]. by iFrame.
  Qed.

  Lemma wps_utf8_probe e f p iv n out Φ :
    uf_layout f -> val_to_Z iv i64 = Some n ->
    uf_inputs f p iv out -∗
    (uf_inputs f p iv out -∗
      WP LogicalAnd (IntOp i32) (IntOp i32) i32 (Val (i2v (bool_to_Z (bool_decide (n = 1))) i32))
        (BinOp (LtOp i32) (IntOp i32) (IntOp i32)
          (UnOp (CastOp (IntOp i32)) (IntOp u8) (first_octet (uf_s f))) (i2v 128 i32))
      {{ v, WPs (if{IntOp i32, Some "#2"}: (Val v) then Goto "#64" else Goto "#68")
        {{ utf8_blocks e f, uf_post f Φ }} }}) -∗
    WPs Goto "#1" {{ utf8_blocks e f, uf_post f Φ }}.
  Proof.
    iIntros ([_ [Hn _]] Hi) "(Hs & Hn & Hout) Hnext".
    utf8_jump. wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hi with "Hn"). iIntros "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 1); [done|done|]. iNext.
    by iApply ("Hnext" with "[$Hs $Hn $Hout]").
  Qed.

  (* The byte load is skipped completely on a longer input. *)
  Lemma wps_utf8_many e f p iv n out Φ :
    uf_layout f -> val_to_Z iv i64 = Some n -> n ≠ 1 ->
    uf_inputs f p iv out -∗
    (uf_inputs f p iv out -∗ WPs Goto "#2" {{ utf8_blocks e f, uf_post f Φ }}) -∗
    WPs Goto "#1" {{ utf8_blocks e f, uf_post f Φ }}.
  Proof.
    iIntros (Hl Hi Hn) "Ha Hnext".
    iApply (wps_utf8_probe _ _ _ _ _ _ _ Hl Hi with "Ha"). iIntros "Ha".
    rewrite bool_decide_false; last done. iApply wp_and_false.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. utf8_jump. by iApply "Hnext".
  Qed.

  Lemma wps_utf8_single e f p iv out b Φ :
    uf_layout f -> val_to_Z iv i64 = Some 1 ->
    uf_inputs f p iv out -∗ byte_buffer p [b] -∗
    (uf_inputs f p iv out -∗ byte_buffer p [b] -∗
      WPs Goto (if decide (b < 128) then "#64" else "#2") {{ utf8_blocks e f, uf_post f Φ }}) -∗
    WPs Goto "#1" {{ utf8_blocks e f, uf_post f Φ }}.
  Proof.
    iIntros (Hl Hi) "Ha Hbyte Hnext".
    iApply (wps_utf8_probe _ _ _ _ _ _ _ Hl Hi with "Ha"). iIntros "(Hs & Hn & Hout)".
    iApply wp_and_true. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_first_octet _ _ _ _ (proj1 Hl) with "Hs Hbyte"). iIntros (v Hv) "Hs Hbyte".
    iApply (wp_integer_cast _ _ _ _ _ Hv).
    { have H := val_to_Z_in_range _ _ _ Hv. change (0 ≤ b ≤ 255) in H.
      change (-2147483648 ≤ b ≤ 2147483647). lia. }
    iIntros (u Hu). iApply (wp_int_lt _ _ _ b 128); [done|done|]. iNext.
    destruct (decide (b < 128)).
    - rewrite bool_decide_true; last done.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply ("Hnext" with "[$Hs $Hn $Hout] Hbyte").
    - rewrite bool_decide_false; last done.
      iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. utf8_jump.
      by iApply ("Hnext" with "[$Hs $Hn $Hout] Hbyte").
  Qed.
End Head.
