From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import GCAllocRaw MemCopyModel PrependFrame
  PrependCopy PrependArray PrependRelease PrependInvoke.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Fill.
  Context `{!refinedcG Σ}.

  Lemma wps_pp_fill e f t p x a k q xs s v cap Φ Ψ :
    pp_layout f -> val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    Z.of_nat (length xs) < max_int i64 -> Z.of_nat (length xs) * 8 ∈ u64 ->
    (length xs ≤ cap)%nat ->
    fntbl_entry (pp_copy e) memcpy_body -∗ pp_params f t p x a k -∗
    pp_result f ↦|void*| -∗ pp_stack f ↦ val_of_loc s -∗ pp_count f ↦ v -∗
    pp_tuple a q xs -∗ word_array s (S cap) -∗ pp_target e t p x a k q xs Φ -∗
    pp_finish e f s (word_array s (S cap)) Φ Ψ -∗
    WPs Goto "#1" {{ pp_blocks e f, pp_post f Ψ }}.
  Proof.
    iIntros (Hl Hv Hcount Hsize Hcap)
      "#Hcopy (Ht & Hp & Hx & Ha & Hk) Hr Hs Hn Htuple Hspace Hcall Hend".
    pose proof Hl as (_ & _ & Hx & _ & _ & _ & _ & _ & Hs).
    iDestruct (pp_open _ _ _ Hcap with "Hspace") as "(Hfirst & Hrest & Hbuild)".
    iDestruct "Hrest" as (old Hlen) "Hold".
    iAssert (loc_in_bounds s 0) as "#Hbound".
    { iDestruct "Hfirst" as (word) "(_ & _ & Hfirst)".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hfirst"). }
    pp_jump. wps_bind.
    iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
    set obj := val_of_loc x. wps_bind. subst obj. wp_bind.
    iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply (wp_ptr_offset _ _ _ _ _ 0); [apply val_to_of_loc|done|by rewrite offset_loc_0|].
    iNext. rewrite offset_loc_0.
    iApply (wps_store _ _ _ PtrOp with "Hfirst"); first apply val_of_loc_n_length.
    iIntros (_) "Hfirst". wps_bind.
    iApply (wp_pp_memcpy e f a q xs s v old _ Hl Hv Hsize Hlen
      with "Hcopy Htuple Hs Ha Hn Hold").
    iIntros (ignored) "Htuple Hs Ha Hn Hrest".
    iPoseProof ("Hbuild" with "Hfirst Hrest") as "Hvector".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply (wps_pp_invoke e f t p x a k q xs s v _ Φ Ψ Hl Hv Hcount with
      "[$Ht $Hp $Hx $Ha $Hk] Hr Hs Hn Htuple Hvector Hcall Hend").
  Qed.
End Fill.
