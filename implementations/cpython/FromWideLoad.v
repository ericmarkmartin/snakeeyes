From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import ReserveCells UCS4Room UCS4Widen FromWideWord.

Local Open Scope Z_scope.

Definition fw_load (a : loc) r :=
  match r with
  | WideCast =>
      UnOp (CastOp (IntOp u32)) (IntOp i32) (use{IntOp i32} (!{PtrOp} (Val a)))%E
  | WideWord =>
      (use{IntOp u32} (UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))))%E
  end.

Section Load.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_fw_unit a p q c Φ :
    has_layout_loc p (it_layout i32) -> c ∈ i32 ->
    pointer_word a p -∗ p ↦{q} i2v c i32 -∗
    (pointer_word a p -∗ p ↦{q} i2v c i32 -∗ Φ (i2v c i32)) -∗
    WP (use{IntOp i32} (!{PtrOp} (Val a)))%E {{ Φ }}.
  Proof.
    iIntros (Hp Hc) "Ha Hc Hnext". wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|done|exact (i2v_length _ _)|].
    have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ Hc).
    iNext. iIntros (st) "Hc". rewrite (mem_cast_id_int _ _ _ Hv).
    by iApply ("Hnext" with "Ha Hc").
  Qed.

  (* The corresponding unsigned load and the cast agree whenever both
     are defined. Only the former also handles negative wchar_t input. *)
  Lemma wp_fw_load r a p q c Φ :
    has_layout_loc p (it_layout i32) -> readable r c ->
    pointer_word a p -∗ p ↦{q} i2v c i32 -∗
    (pointer_word a p -∗ p ↦{q} i2v c i32 -∗ Φ (i2v (as_word c) u32)) -∗
    WP fw_load a r {{ Φ }}.
  Proof.
    iIntros (Hp [Hc Hcast]) "Ha Hc Hnext".
    have Hword := unit_encoded _ _ (as_word_range _ Hc).
    destruct r; rewrite /fw_load.
    - iApply wp_operand. iApply (wp_fw_unit _ _ _ _ _ Hp Hc with "Ha Hc"). iIntros "Ha Hc".
      have Hraw := unit_encoded _ _ Hc.
      iApply (wp_cast_int _ _ (i2v (as_word c) u32) c); first exact (val_to_of_Z _ _ _ _ Hraw).
      { rewrite (val_of_Z_to_prov _ _ _ _ Hraw).
        have Heq : as_word c = c by rewrite /as_word decide_False; lia.
        by rewrite Heq in Hword |- *. }
      iNext. by iApply ("Hnext" with "Ha Hc").
    - rewrite (as_word_bytes _ Hc). wp_bind.
      iApply (read_cursor with "Ha"). iIntros "Ha". wp_bind. iApply wp_cast_loc; first apply val_to_of_loc.
      iNext. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|done|exact (i2v_length _ _)|].
      iNext. iIntros (st) "Hc". rewrite (mem_cast_id_int _ _ _ (val_to_of_Z _ _ _ _ Hword)).
      by iApply ("Hnext" with "Ha Hc").
  Qed.

  Lemma fw_split p q c s :
    p ↦{q} units Wide (c :: s) ⊣⊢ p ↦{q} i2v c i32 ∗ ucs_advance p 1 ↦{q} units Wide s.
  Proof.
    have -> : units Wide (c :: s) = (i2v c i32 ++ units Wide s)%list by done.
    by rewrite heap_mapsto_app i2v_length.
  Qed.

  Lemma fw_bounds p q s k :
    (k ≤ length s)%nat ->
    p ↦{q} units Wide s -∗ loc_in_bounds (ucs_advance p k) 0.
  Proof.
    iIntros (Hk) "Hsrc". iDestruct (heap_mapsto_loc_in_bounds with "Hsrc") as "#Hb".
    iEval (rewrite units_length) in "Hb". iApply (loc_in_bounds_offset with "Hb"); first done.
    all: rewrite /ucs_advance; simpl; unfold addr; lia.
  Qed.
End Load.
