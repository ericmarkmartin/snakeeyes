From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Input UCS4Widen
  UnicodeCompareLabels UnicodeCompareBlocks UnicodeCompareSetup.

Local Open Scope Z_scope.

Section Guard.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  (* The first cursor and end always have the same allocation. Keep
     it live through the last test, including for a zero-length input. *)
  Lemma wps_uo_guard t d r x s α P yes no Q Φ :
    (P ⊢ alloc_alive_loc (source_at d x (length s))) ->
    uo_ready t d r (source_at d x (length s)) -∗ d ↦{α} native_units x s -∗ P -∗
    (uo_ready t d r (source_at d x (length s)) -∗ d ↦{α} native_units x s -∗ P -∗
      WPs Goto (if bool_decide (0 < character_count s) then yes else no) {{ Q, Φ }}) -∗
    WPs uo_guard_expr t yes no {{ Q, Φ }}.
  Proof.
    iIntros (Hlive) "((Hd & Hr & Hz) & Hwords) Hraw HP Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hraw") as "#Hstart".
    iDestruct (source_end_bounds with "Hraw") as "#Hend".
    rewrite /uo_guard_expr. wps_bind. iApply wp_left_operand.
    iApply (read_cursor with "Hd"). iIntros "Hd".
    iApply wp_right_operand. iApply (read_cursor with "Hz"). iIntros "Hz".
    iApply (wp_ptr_relop _ _ _ _ _ _ _ (bool_decide (0 < character_count s)) i32
      with "Hstart Hend"); [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool| |].
    - rewrite /source_at unit_offset /=. do 2 f_equal. apply bool_decide_ext.
      unfold addr, character_count. destruct x; cbn [unit_kind]; lia.
    - iSplit.
      + iApply (alloc_alive_loc_mono (source_at d x (length s)) d); first done.
        by iApply Hlive.
      + iSplit; first by iApply Hlive.
        iNext. iSpecialize ("Hnext" with "[Hd Hr Hz Hwords] Hraw HP"); first by iFrame.
        destruct (bool_decide (0 < character_count s)).
        * by iApply (wps_if _ _ _ _ _ _ _ 1).
        * by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.
End Guard.
