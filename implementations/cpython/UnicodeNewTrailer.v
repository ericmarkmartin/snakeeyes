From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeRecord UnicodeUnit UnicodeFetch
  UnicodeTrailer UnicodeNewFrame IntegerCell.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.

  Local Ltac tail_zero Hd width :=
    iApply (wps_canonical_terminator width _ _ _ _ _ _ _ Hd with "Hd Hn Hzero");
    iIntros "Hd Hn Hzero".

  Local Ltac tail_cache Hu :=
    iApply (wps_clear_utf8 _ _ _ _ _ Hu with "Hp Hu Hcache");
    iIntros "Hu Hcache".

  Local Ltac tail_done Hk Hkv :=
    iDestruct (forget_integer with "Hn") as "Hn";
    iDestruct (forget_integer with "Ha") as "Ha";
    iDestruct (forget_int _ _ _ _ Hk Hkv with "Hk") as "Hk";
    iApply ("Hnext" with "Hu Hd [$Hn $Hk $Ha]"); by iFrame.

  (* Compact ASCII has no separate UTF-8 cache. The other one-byte
     case writes the terminator before the cache. At wider widths the
     implementation initializes the cache first. *)
  Lemma wps_new_trailer e f p c n Ψ :
    has_layout_loc (nu_unicode f) void* -> has_layout_loc (nu_data f) void* ->
    loc_in_bounds p (new_extent c) -∗
    nu_unicode f ↦ val_of_loc p -∗ nu_data f ↦ val_of_loc (new_start p c) -∗
    new_parameters f c n -∗ blank_trailer p c n -∗
    (nu_unicode f ↦ val_of_loc p -∗ nu_data f ↦ val_of_loc (new_start p c) -∗
      new_values f -∗ initialized_trailer p c n -∗
      WPs Goto "#7" {{ new_blocks e f, Ψ }}) -∗
    WPs (if{IntOp i32, Some "#7"}: use{IntOp i32} (Val (nu_ascii f))
      then Goto "#8" else Goto "#9") {{ new_blocks e f, Ψ }}.
  Proof.
    iIntros (Hu Hd) "#Hp Hu Hd (Hn & (%Hk & %kv & %Hkv & Hk) & Ha) [Hzero Hcache] Hnext".
    iApply (wps_if_flag with "Ha"). iIntros "Ha".
    destruct c.
    - new_jump. tail_zero Hd ByteWidth. tail_done Hk Hkv.
    - new_jump.
      iApply (wps_kind_eq _ _ _ 1 _ _ _ _ _ Hk Hkv with "Hk"); first done. iIntros "Hk".
      new_jump. tail_zero Hd ByteWidth. tail_cache Hu. tail_done Hk Hkv.
    - new_jump.
      iApply (wps_kind_eq _ _ _ 1 _ _ _ _ _ Hk Hkv with "Hk"); first done. iIntros "Hk".
      new_jump. tail_cache Hu.
      iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Hk Hkv with "Hk"); first done. iIntros "Hk".
      new_jump. tail_zero Hd ShortWidth. tail_done Hk Hkv.
    - new_jump.
      iApply (wps_kind_eq _ _ _ 1 _ _ _ _ _ Hk Hkv with "Hk"); first done. iIntros "Hk".
      new_jump. tail_cache Hu.
      iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Hk Hkv with "Hk"); first done. iIntros "Hk".
      new_jump. tail_zero Hd LongWidth. tail_done Hk Hkv.
  Qed.
End Finish.
