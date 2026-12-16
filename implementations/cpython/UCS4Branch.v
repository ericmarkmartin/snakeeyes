From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Input UCS4Step.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition narrow_width (byte : bool) := if byte then ByteWidth else ShortWidth.
Definition narrow_slots f (byte : bool) := if byte then uf_byte f else uf_short f.
Definition loop_limit a (group : bool) := if group then cv_until a else cv_end a.

Definition narrow_test (byte group : bool) :=
  if byte then (if group then "#11" else "#14") else (if group then "#22" else "#25").
Definition narrow_body (byte group : bool) :=
  if byte then (if group then "#12" else "#15") else (if group then "#23" else "#26").
Definition narrow_exit (byte group : bool) :=
  if byte then (if group then "#13" else "#16") else (if group then "#24" else "#27").

Definition ucs_test a byte group :=
  (if{IntOp i32, None}: (use{PtrOp} (Val (cv_iter a))) <{PtrOp, PtrOp, i32}
       (use{PtrOp} (Val (loop_limit a group)))
   then Goto (narrow_body byte group)
   else Goto (narrow_exit byte group))%E.

(* All four loops reuse the same control proof. Check each lookup
   definitionally against the extracted and substituted source. *)
Lemma ucs_test_lookup e f byte group :
  ucs_blocks e f !! narrow_test byte group =
    Some (ucs_test (narrow_slots f byte) byte group).
Proof. by destruct byte, group. Qed.

Lemma ucs_step_lookup e f byte group :
  ucs_blocks e f !! narrow_body byte group =
    Some (ucs_step (narrow_slots f byte) (narrow_width byte) group (Goto (narrow_test byte group))).
Proof. by destruct byte, group. Qed.

Section Test.
  Context `{!refinedcG Σ}.

  (* A nonempty suffix or a fraction of the original payload can
     witness liveness at the one-past cursor. No load uses that cursor. *)
  Lemma wp_native_compare a b d width q s (P : iProp Σ) (Φ : val -> iProp Σ) :
    (P ⊢ alloc_alive_loc (source_at d width (length s))) ->
    pointer_word a d -∗ pointer_word b (source_at d width (length s)) -∗
    d ↦{q} native_units width s -∗ P -∗
    (pointer_word a d -∗ pointer_word b (source_at d width (length s)) -∗
      d ↦{q} native_units width s -∗ P -∗
      Φ (i2v (bool_to_Z (bool_decide (0 < character_count s))) i32)) -∗
    WP BinOp (LtOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (use{PtrOp} (Val b))%E {{ Φ }}.
  Proof.
    iIntros (Htail) "[%Ha Ha] [%Hb Hb] Hsrc Htail Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Hstart".
    iDestruct (source_end_bounds with "Hsrc") as "#Hend".
    iApply wp_left_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop _ _ _ _ _ _ _ (bool_decide (0 < character_count s)) i32
      with "Hstart Hend"); [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool| |].
    - rewrite /source_at unit_offset /= bool_decide_true; last done.
      do 2 f_equal. apply bool_decide_ext. unfold addr, character_count.
      destruct width; cbn [unit_kind]; lia.
    - iSplit.
      + iApply (alloc_alive_loc_mono (source_at d width (length s)) d); first done.
        by iApply (Htail with "Htail").
      + iSplit; first by iApply (Htail with "Htail").
        iNext. by iApply ("Hnext" with "[$Ha] [$Hb] Hsrc Htail").
  Qed.
  Lemma wp_ucs_compare a b d width q s tail (Φ : val -> iProp Σ) :
    length tail ≠ 0%nat ->
    pointer_word a d -∗ pointer_word b (source_at d width (length s)) -∗
    d ↦{q} native_units width s -∗ source_at d width (length s) ↦{q} tail -∗
    (pointer_word a d -∗ pointer_word b (source_at d width (length s)) -∗
      d ↦{q} native_units width s -∗ source_at d width (length s) ↦{q} tail -∗
      Φ (i2v (bool_to_Z (bool_decide (0 < character_count s))) i32)) -∗
    WP BinOp (LtOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (use{PtrOp} (Val b))%E {{ Φ }}.
  Proof.
    intros Htail. apply wp_native_compare. iIntros "Htail".
    by iApply (heap_mapsto_alive with "Htail").
  Qed.
End Test.
