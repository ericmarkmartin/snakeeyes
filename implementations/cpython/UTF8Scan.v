From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack CString Branch.
From SnakeEyes.CPython Require Import BufferAddress UTF8Frame UTF8Allocation UTF8Copy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Scan.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (K : Z -> iProp Σ).

  Definition prefix_result p data K v :=
    (∃ k, ⌜val_to_Z v i64 = Some k ∧ 0 ≤ k ≤ character_count data⌝ ∗
       byte_buffer p data ∗ K k)%I.

  (* A partial copy enters the writer with its position still obtainable
     by subtracting starts from s. Only the complete copy can return u. *)
  Lemma wps_utf8_scan e f p iv out u data K Φ :
    uf_layout f -> data ≠ [] ->
    uf_inputs f p iv out -∗ uf_storage f p (character_count data) u -∗
    ascii_calls e p (character_count data) u (prefix_result p data K) -∗
    (∀ k, ⌜0 ≤ k ≤ character_count data⌝ -∗ uf_inputs f (p +ₗ k) iv out -∗
      uf_storage f p (character_count data) u -∗ byte_buffer p data -∗ K k -∗
      WPs Goto (if decide (k = character_count data) then "#57" else "#4")
        {{ utf8_blocks e f, uf_post f Φ }}) -∗
    WPs Goto "#3" {{ utf8_blocks e f, uf_post f Φ }}.
  Proof.
    iIntros (Hl Hne) "(Hs & Hn & Hout) Hmem Hrun Hnext". have Hs := proj1 Hl.
    utf8_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ascii_expr _ _ _ _ _ _ _ Hl with "Hs Hmem Hrun").
    iIntros (v) "Hs (%Hmem & Hbase & Hend & Hu) Hk".
    iDestruct "Hk" as (k [Hv Hrange]) "[Hp Hk]".
    iDestruct (buffer_cursor _ _ _ Hrange with "Hp") as "#Hcur".
    iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply (wp_add_bytes _ _ _ _ Hv with "Hcur").
    iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (_) "Hs". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ (proj1 (proj2 Hmem)) with "Hend"). iIntros "Hend".
    iApply (wp_buffer_at_end _ _ _ _ Hne Hrange with "Hp"). iIntros "Hp".
    iSpecialize ("Hnext" $! k with "[] [$Hs $Hn $Hout] [$Hbase $Hend $Hu] Hp Hk");
      [done|done|].
    destruct (decide (k = character_count data)).
    - rewrite bool_decide_true; last done.
      by iApply (wps_if _ _ _ _ _ _ _ 1).
    - rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. by utf8_jump.
  Qed.
End Scan.
