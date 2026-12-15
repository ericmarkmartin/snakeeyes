From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch IntBranch Ssize Indexed Memory.
From SnakeEyes.CPython Require Import Fields TruthOps ReserveCells Payload GCMalloc
  ListCells ListSliceCode ListSliceFrame ListSliceBody.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Save.
  Context `{!refinedcG Σ}.

  Definition slice_bytes l : iProp Σ :=
    (∃ v, ⌜has_layout_loc (sv_bytes l) (it_layout u64) ∧ val_to_Z v u64 = Some 8⌝ ∗
      sv_bytes l ↦ v)%I.

  (* Exactly one retiring reference fits in the local eight-pointer buffer. *)
  Lemma wps_delete_save e f l p base Φ :
    slice_layout f -> sf_self f ↦ val_of_loc p -∗ list_items p base -∗
    number (sv_original l) 1 -∗ sv_item l ↦|void*| -∗ sv_bytes l ↦|it_layout u64| -∗
    (sf_self f ↦ val_of_loc p -∗ list_items p base -∗ number (sv_original l) 1 -∗
      pointer_word (sv_item l) base -∗ slice_bytes l -∗
      WPs Goto "#27" {{ locked_blocks e f l, Φ }}) -∗
    WPs Goto "#4" {{ locked_blocks e f l, Φ }}.
  Proof.
    iIntros ([Ha _]) "Ha Hitems Hcount Hit Hs Hnext".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Harray".
    iDestruct "Hcount" as (ov [Ho Hov]) "Ho".
    locked_jump. wps_bind. iApply ("Harray" with "[$Ha $Hitems]"). iIntros "[Ha Hitems]".
    iApply (wps_store _ _ _ PtrOp with "Hit"); first apply val_of_loc_n_length.
    iIntros (Hit) "Hit". wps_bind. iApply wp_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Ho Hov with "Ho"). iIntros "Ho".
    iApply (wp_integer_cast _ _ 1); [done|done|]. iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ 1 8 8); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply (wp_integer_cast _ _ 8); [by eapply val_to_of_Z|done|].
    iIntros (w Hw).
    iApply (wps_store _ _ _ (IntOp u64) with "Hs"); first exact (val_to_Z_length _ _ _ Hw).
    iIntros (Hs) "Hs". wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hs Hw with "Hs"). iIntros "Hs".
    iApply (wps_if _ _ _ _ _ _ _ 8); first done.
    locked_jump. wps_bind. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Hs Hw with "Hs"). iIntros "Hs".
    iApply (wp_integer_cast _ _ 8); [done|done|]. iIntros (v Hv).
    iApply (wp_int_gt _ _ _ 8 64); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. locked_jump.
    iApply ("Hnext" with "Ha Hitems [Ho] [$Hit] [Hs]"); [iExists ov|done|iExists w]; by iFrame.
  Qed.
End Save.
