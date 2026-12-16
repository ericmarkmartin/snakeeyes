From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory ASCIICursors
  ASCIIFrame MemCopyModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma scanned_range bs :
  scan_size bs ≤ max_int i64 -> scanned bs ∈ ptrdiff_t ∧ scanned bs ∈ u64.
Proof.
  intros H. have Hk := scanned_bound bs. change (scan_size bs ≤ 9223372036854775807) in H.
  change (-9223372036854775808 ≤ scanned bs ≤ 9223372036854775807 ∧
           0 ≤ scanned bs ≤ 18446744073709551615). lia.
Qed.

Section Result.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  (* Only the ASCII prefix is overwritten, even when the first byte of
     the input is already non-ASCII and memcpy is called with n = 0. *)
  Lemma wp_copy_prefix copy R p q bs old nv Φ :
    length old = length bs -> val_to_Z nv u64 = Some (scanned bs) ->
    fntbl_entry copy memcpy_body -∗ scan_view R p bs -∗ R -∗ q ↦ old -∗
    (R -∗ q ↦ scan_output bs old -∗ Φ (val_of_loc q)) -∗
    WP Call (Val copy) [Val q; Val p; Val nv] {{ Φ }}.
  Proof.
    iIntros (Hlen Hv) "#Hcopy [_ #Hview] HR Hold Hnext".
    destruct (scan_prefix_split bs) as [tail [Heq _]].
    have Htake : length (take (length (scan_prefix bs)) old) = length (scan_bytes (scan_prefix bs)).
    { have H := scan_prefix_bound bs. rewrite length_take /scan_bytes length_fmap. lia. }
    have Hn : val_to_Z nv u64 = Some (Z.of_nat (length (scan_bytes (scan_prefix bs)))).
    { by rewrite /scan_bytes length_fmap. }
    iDestruct ("Hview" with "HR") as "[Hp Hclose]".
    iEval (rewrite {1}Heq /scan_bytes fmap_app heap_mapsto_app) in "Hp".
    iDestruct "Hp" as "[Hsrc Htail]".
    iEval (rewrite -{1}(take_drop (length (scan_prefix bs)) old) heap_mapsto_app Htake) in "Hold".
    iDestruct "Hold" as "[Hdst Hrest]".
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Htake Hn with "Hcopy Hdst Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "(%Heqv & Hdst & Hsrc)". subst v.
    iApply ("Hnext" with "[Hclose Hsrc Htail] [Hdst Hrest]").
    - iEval (rewrite {1}Heq /scan_bytes fmap_app heap_mapsto_app) in "Hclose".
      iApply "Hclose". by iFrame.
    - rewrite /scan_output heap_mapsto_app. by iFrame.
  Qed.

  Lemma wps_scan_finish copy f R p bs Φ :
    has_layout_loc (sc_p f) void* -> has_layout_loc (sc_start f) void* ->
    scan_size bs ≤ max_int i64 ->
    scan_view R p bs -∗ R -∗
    sc_p f ↦ val_of_loc (p +ₗ scanned bs) -∗ sc_start f ↦ val_of_loc p -∗
    (∀ v, ⌜val_to_Z v i64 = Some (scanned bs)⌝ -∗ R -∗
      sc_p f ↦|void*| -∗ sc_start f ↦|void*| -∗ Φ v) -∗
    WPs Return (scan_count (sc_p f) (sc_start f) i64) {{ scan_blocks copy f, Φ }}.
  Proof.
    iIntros (Ha Hbase Hlen) "#Hview HR Ha Hbase Hnext". wps_bind.
    have [Hn _] := scanned_range bs Hlen.
    iApply (wp_scan_count _ _ _ _ _ _ _ Ha Hbase Hn Hn with "Ha Hbase Hview HR").
    iIntros (v Hv) "Ha Hbase HR". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hbase with "Hbase") as "Hbase".
    by iApply ("Hnext" with "[] HR Ha Hbase").
  Qed.

  Lemma wps_scan_memcpy copy f R p q bs old Φ :
    has_layout_loc (sc_p f) void* -> has_layout_loc (sc_start f) void* ->
    has_layout_loc (sc_dest f) void* -> scan_size bs ≤ max_int i64 -> length old = length bs ->
    fntbl_entry copy memcpy_body -∗ scan_view R p bs -∗ R -∗ q ↦ old -∗
    sc_p f ↦ val_of_loc (p +ₗ scanned bs) -∗ sc_start f ↦ val_of_loc p -∗
    sc_dest f ↦ val_of_loc q -∗
    (∀ v, ⌜val_to_Z v i64 = Some (scanned bs)⌝ -∗ R -∗ q ↦ scan_output bs old -∗
      sc_p f ↦|void*| -∗ sc_start f ↦|void*| -∗ sc_dest f ↦|void*| -∗ Φ v) -∗
    WPs Goto "#4" {{ scan_blocks copy f, Φ }}.
  Proof.
    iIntros (Ha Hbase Hdest Hlen Hold) "#Hcopy #Hview HR Hold Ha Hbase Hdest Hnext".
    have [Hn Hk] := scanned_range bs Hlen.
    scan_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hdest with "Hdest"). iIntros "Hdest".
    iApply (wp_ptr_local _ _ _ Hbase with "Hbase"). iIntros "Hbase".
    iApply (wp_scan_count _ _ _ _ _ _ _ Ha Hbase Hn Hk with "Ha Hbase Hview HR").
    iIntros (v Hv) "Ha Hbase HR".
    iApply (wp_copy_prefix _ _ _ _ _ _ _ _ Hold Hv with "Hcopy Hview HR Hold").
    iIntros "HR Hout". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply (wps_scan_finish _ _ _ _ _ _ Ha Hbase Hlen with "Hview HR Ha Hbase").
    iIntros (r Hr) "HR Ha Hbase". iPoseProof (forget_pointer _ _ Hdest with "Hdest") as "Hdest".
    by iApply ("Hnext" with "[] HR Hout Ha Hbase Hdest").
  Qed.
End Result.
