From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import VectorCall.
From SnakeEyes.CAPI Require Import Stack PointerArray VectorArray.
From SnakeEyes.CPython Require Import GCAllocRaw VectorUnboundFrame.

Local Open Scope Z_scope.

Section Pair.
  Context `{!refinedcG Σ}.

  Lemma pair_uninit m :
    m ↦|mk_array_layout void* 2| -∗ m ↦|void*| ∗ (m offset{void*}ₗ 1) ↦|void*|.
  Proof. iIntros "H". by iApply (word_array_cons m 1 with "H"). Qed.

  Lemma pair_forget m p q :
    pointer_array m 1 [p; q] -∗ m ↦|mk_array_layout void* 2|.
  Proof.
    iIntros "(%Hm & Hp & _ & Hq & _)".
    have Hlen : length (val_of_loc p) = 8%nat by apply val_of_loc_n_length.
    iExists (val_of_loc p ++ val_of_loc q). iSplit.
    { iPureIntro. rewrite /has_layout_val length_app Hlen.
      have Hlen' : length (val_of_loc q) = 8%nat by apply val_of_loc_n_length.
      by rewrite Hlen'. }
    iSplit; first done. rewrite heap_mapsto_app Hlen. by iFrame.
  Qed.

  Lemma wps_pointer_init blocks Φ m i a p s :
    0 ≤ i ≤ 1 -> has_layout_loc a void* ->
    (m offset{void*}ₗ i) ↦|void*| -∗ a ↦ val_of_loc p -∗
    (⌜has_layout_loc (m offset{void*}ₗ i) void*⌝ -∗
      (m offset{void*}ₗ i) ↦ val_of_loc p -∗ a ↦|void*| -∗ WPs s {{ blocks, Φ }}) -∗
    WPs ((Val m) at_offset{void*, PtrOp, IntOp i32} (i2v i i32) <-{PtrOp}
      use{PtrOp} (Val a); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hi Ha) "Hm Ha Hk".
    iAssert (loc_in_bounds (m offset{void*}ₗ i) 0) with "[Hm]" as "#Hbounds".
    { iDestruct "Hm" as (v Hv Hm) "Hm". by iApply (heap_mapsto_loc_in_bounds_0 with "Hm"). }
    wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    set ptr := val_of_loc p. wps_bind. subst ptr.
    iApply (wp_ptr_offset _ _ m _ _ i with "Hbounds"); first apply val_to_of_loc.
    - destruct (Z.eq_dec i 0); [subst|replace i with 1 by lia]; done.
    - iNext.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". iApply ("Hk" with "[] Hm"); first done.
      by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wps_pair_init blocks Φ m a b p q s :
    has_layout_loc a void* -> has_layout_loc b void* ->
    m ↦|mk_array_layout void* 2| -∗ a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗
    (pointer_array m 1 [p; q] -∗ a ↦|void*| -∗ b ↦|void*| -∗ WPs s {{ blocks, Φ }}) -∗
    WPs ((Val m) at_offset{void*, PtrOp, IntOp i32} (i2v 0 i32) <-{PtrOp} use{PtrOp} (Val a);
         (Val m) at_offset{void*, PtrOp, IntOp i32} (i2v 1 i32) <-{PtrOp} use{PtrOp} (Val b);
         s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb) "Hm Ha Hb Hk". iDestruct (pair_uninit with "Hm") as "[Hx Hy]".
    iApply (wps_pointer_init _ _ m 0 _ _ _ ltac:(done) Ha with "[Hx] Ha"); first by rewrite offset_loc_0.
    iIntros (Hx) "Hx Ha". iApply (wps_pointer_init _ _ m 1 _ _ _ ltac:(done) Hb with "Hy Hb").
    iIntros (Hy) "Hy Hb". iApply ("Hk" with "[Hx Hy] Ha Hb").
    rewrite offset_loc_0 in Hx. iEval (rewrite offset_loc_0) in "Hx".
    rewrite !pointer_array_cons pointer_array_nil. by iFrame.
  Qed.

  Definition comparison_cells m p q (unbound : bool) : iProp Σ :=
    cells FunctionEntry (method_vector m unbound) (1/2)
      (if unbound then None else Some p) (if unbound then [p; q] else [q]).

  Lemma loan_comparison_cells m p q unbound :
    pointer_array m 1 [p; q] -∗
      loc_in_bounds (method_vector m unbound) 0 ∗ comparison_cells m p q unbound ∗
      (comparison_cells m p q unbound -∗ m ↦|mk_array_layout void* 2|).
  Proof.
    iIntros "H". iSplit.
    { iDestruct "H" as "(_ & Hp & _ & Hq & _)".
      destruct unbound; [iApply (heap_mapsto_loc_in_bounds_0 with "Hp")|
                          iApply (heap_mapsto_loc_in_bounds_0 with "Hq")]. }
    destruct unbound.
    - rewrite /comparison_cells /cells /method_vector.
      iDestruct (loan_array _ (1/2) _ ltac:(done) with "H") as "[$ H]".
      iIntros "H'". iApply (pair_forget _ p q). by iApply "H".
    - rewrite /comparison_cells /cells /method_vector /before offset_loc_offset_loc offset_loc_0.
      iDestruct "H" as "(%Hm & Hp & Hq)".
      iDestruct (loan_array (m offset{void*}ₗ 1) (1/2) [q] ltac:(done) with "Hq") as "[Hq Hq']".
      iSplitL "Hp Hq". { rewrite pointer_array_cons pointer_array_nil. by iFrame. }
      iIntros "[(_ & Hp & _) Hq]". iDestruct ("Hq'" with "Hq") as "Hq".
      iApply (pair_forget _ p q). rewrite pointer_array_cons. by iFrame.
  Qed.
End Pair.
