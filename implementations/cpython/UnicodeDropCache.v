From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen SequenceCheck LongWord
  ShortCircuit UnicodeRecord UnicodeClass UnicodePayload UnicodeFlags UnicodeAppendWidths
  UnicodeResizeGuard UnicodeMoveFrame UnicodeCacheEmpty UnicodeDropFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ}.

  (* Only an indirect object has a data.any pointer at offset 56.
     In particular a compact ASCII allocation can end before that
     offset, so the short-circuit test is a real safety condition. *)
  Lemma wps_ud_cache e r u f p c n (Ψ : val -> iProp Σ) :
    um_cache_entries e -∗ pointer_word (ud_arg f) p -∗ initialized_record p c n -∗
    (pointer_word (ud_arg f) p -∗ initialized_record p c n -∗
      WPs Goto "#4" {{ ud_blocks e r u f, Ψ }}) -∗
    WPs Goto "#2" {{ ud_blocks e r u f, Ψ }}.
  Proof.
    iIntros "#Hcache Ha Hrecord Hnext".
    iPoseProof "Hcache" as "[(_ & _ & #Hcompact) _]".
    iPoseProof (read_um_empty e p c n with "Hcache") as "#Htest".
    iPoseProof (ua_local _ (ud_arg f) p _ i32 0 with "Htest") as "#Hlocal".
    ud_jump. wps_bind. iApply ("Hlocal" with "[$Ha $Hrecord]"). iIntros (v Hv) "[Ha Hrecord]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). ud_jump. ud_jump.
    wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
    iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cast with "[]") as "#Harg"; first iApply (read_cursor (ud_arg f) p).
    iApply ("Harg" with "Ha"). iIntros "Ha".
    iPoseProof (state_access_initialized p c n) as "#Hstate".
    iPoseProof (wp_snakeeyes_unicode_compact_from with "Hstate Hcompact Hrecord") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (b) "[%Hb Hrecord]".
    have Hcompact : val_to_Z b u32 = Some 1 by rewrite Hb; destruct c.
    iApply (wp_int_eq (i2v 0 u32) _ u32 0 _ _ ltac:(done) Hcompact). iNext.
    iApply wp_and_false. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    ud_jump. by iApply ("Hnext" with "Ha Hrecord").
  Qed.
End Cache.
