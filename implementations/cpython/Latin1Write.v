From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ASCIIMask ASCIICursors BufferStorage ReserveCells UCS4Widen
  BytesWriterArea Latin1Expression.

Local Open Scope Z_scope.

Definition latin_emit piece k (cursor previous : loc) s :=
  (Val previous <-{PtrOp} use{PtrOp} (Val cursor);
   Val cursor <-{PtrOp} ((use{PtrOp} (Val cursor)) at_offset{it_layout u8, PtrOp, IntOp i32} (i2v 1 i32));
   !{PtrOp} (Val previous) <-{IntOp u8} latin_value piece k; s)%E.

Section Write.
  Context `{!refinedcG Σ}.

  Lemma writer_cons p n b bs :
    p ↦ [MByte b None] -∗ writer_filled (p +ₗ 1) n bs -∗ writer_filled p (S n) (b :: bs).
  Proof.
    iIntros "Hb (%Hlen & Hbs & Hroom)".
    rewrite /writer_filled /scan_bytes fmap_cons (heap_mapsto_cons _ _ (scan_bytes bs)) length_cons Nat.sub_succ.
    iFrame "Hb Hbs". iSplit; first by iPureIntro; lia.
    rewrite Nat2Z.inj_succ -Z.add_1_l -shift_loc_assoc. done.
  Qed.

  (* Advance the cursor once while retaining the old address for
     the store. At the last byte the new cursor is one past it. *)
  Lemma wps_latin_emit piece k cursor previous p n b s Q Φ :
    pointer_word cursor p -∗ previous ↦|void*| -∗
    latin_loaded k b -∗ byte_block p (S n) -∗
    (pointer_word cursor (p +ₗ 1) -∗ previous ↦|void*| -∗ latin_loaded k b -∗
      p ↦ [MByte (latin_octet piece b) None] -∗ byte_block (p +ₗ 1) n -∗
      WPs s {{ Q, Φ }}) -∗
    WPs latin_emit piece k cursor previous s {{ Q, Φ }}.
  Proof.
    iIntros "Hcursor Hprevious Hload Hroom Hnext".
    iEval (rewrite (split_block _ (S n) 1 ltac:(lia)) Nat.sub_1_r /=) in "Hroom".
    iDestruct "Hroom" as "[Hslot Hroom]".
    iAssert (p ↦|it_layout u8|)%I with "[Hslot]" as "Hslot".
    { rewrite block_layout. iFrame. iPureIntro. by apply has_layout_loc_1. }
    iAssert (loc_in_bounds (p +ₗ 1) 0) as "#Hbound".
    { iDestruct "Hroom" as (v Hv) "Hv". by iApply heap_mapsto_loc_in_bounds_0. }
    rewrite /latin_emit. wps_bind. iApply (read_cursor with "Hcursor"). iIntros "Hcursor".
    iApply (wps_store _ _ _ PtrOp with "Hprevious"); first apply val_of_loc_n_length.
    iIntros (Hprevious) "Hprevious". iDestruct "Hcursor" as "[%Hcursor Hcursor]".
    iApply (wps_advance _ _ 1 _ _ _ Hcursor with "Hcursor Hbound"); first done.
    iIntros "Hcursor". wps_bind. iApply (wp_latin_value with "Hload"). iIntros "Hload".
    wps_bind. iApply (wp_ptr_local _ _ _ Hprevious with "Hprevious"). iIntros "Hprevious".
    iApply (wps_store _ _ _ (IntOp u8) with "Hslot"); first done.
    iIntros (_) "Hslot". iPoseProof (forget_pointer _ _ Hprevious with "Hprevious") as "Hprevious".
    by iApply ("Hnext" with "[$Hcursor] Hprevious Hload Hslot Hroom").
  Qed.
End Write.
