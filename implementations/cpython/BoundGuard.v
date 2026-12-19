From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Binary Ternary.
From SnakeEyes.CPython Require Import ReferenceWrappers CheckCallFrame VectorDispatchFrame
  MakeTpCallFrame BoundCallFrame.

Local Open Scope string_scope.

Section Guard.
  Context `{!refinedcG Σ}.
  Variable mt : mt_symbols.

  Definition bc_slot_call t p a k fn (Φ : val -> iProp Σ) :=
    (WP call_three (fn_loc fn) p (val_of_loc a) k {{ r,
       ⌜is_Some (val_to_loc r)⌝ ∗
       WP call_ptr (mt_leave mt) t {{ _,
         WP check_call (mt_check mt) t p r NULL_loc {{ Φ }} }} }})%I.

  (* On recursion failure this dispatcher returns NULL immediately.
     Its caller retains the borrowed argument tuple. *)
  Definition bc_guard t p a k fn (Φ : val -> iProp Σ) :=
    (WP call_pair (mt_enter mt) t (mt_message mt) {{ v,
       ∃ n, ⌜val_to_Z v i32 = Some n⌝ ∗
         if bool_decide (n ≠ 0%Z) then Φ (val_of_loc NULL_loc)
         else bc_slot_call t p a k fn Φ }})%I.

  Variable dict : VectorDictFrame.dict_symbols.
  Variable vector : loc.

  Lemma wps_bc_slot_call f t p a k fn Φ :
    bc_layout f -> has_layout_loc (bc_slot f) void* ->
    bc_params f t p a k -∗ bc_result f ↦|void*| -∗
    bc_slot f ↦ val_of_loc (fn_loc fn) -∗ bc_vector f ↦|void*| -∗
    bc_slot_call t p a k fn Φ -∗
    WPs Goto "#4" {{ bc_blocks mt dict vector f, bc_post f Φ }}.
  Proof.
    iIntros (Hl Hslot) "(Ht & Hp & Ha & Hk) Hr Hslot Hvector Hcall".
    pose proof Hl as (Ht & Hp & Ha & Hk).
    vd_jump. wps_bind. iApply wp_call_bind.
    iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hptr Hleave]".
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ Hptr).
    iIntros (Hr) "Hr". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_wand with "Hleave"). iIntros (ignored) "Hcheck".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    destruct Hptr as [s Hv].
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr". iApply @wp_value.
    iApply (wp_wand with "Hcheck"). iIntros (v) "Hout". iApply wps_return.
    iPoseProof (bc_forget f t p a k Hl with "[$Ht $Hp $Ha $Hk]") as "Hinputs".
    iPoseProof (forget_pointer _ _ Hslot with "Hslot") as "Hslot".
    iPoseProof (forget_reference _ _ _ Hr Hv with "Hr") as "Hr". by iFrame.
  Qed.

  Lemma wps_bc_guard f t p a k fn Φ :
    bc_layout f -> has_layout_loc (bc_slot f) void* ->
    bc_params f t p a k -∗ bc_result f ↦|void*| -∗
    bc_slot f ↦ val_of_loc (fn_loc fn) -∗ bc_vector f ↦|void*| -∗
    bc_guard t p a k fn Φ -∗
    WPs Goto "#3" {{ bc_blocks mt dict vector f, bc_post f Φ }}.
  Proof.
    iIntros (Hl Hslot) "(Ht & Hargs) Hr Hslot Hvector Hguard".
    pose proof Hl as [Ht _].
    vd_jump. rewrite /AddrOf. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht". iApply @wp_value.
    iApply (wp_wand with "Hguard"). iIntros (v) "(%n & %Hv & Hnext)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct (bool_decide (n ≠ 0%Z)).
    - vd_jump. iApply wps_return.
      iPoseProof (bc_forget f t p a k Hl with "[$Ht $Hargs]") as "Hinputs".
      iPoseProof (forget_pointer _ _ Hslot with "Hslot") as "Hslot". by iFrame.
    - vd_jump. by iApply (wps_bc_slot_call _ _ _ _ _ fn _ Hl Hslot
        with "[$Ht $Hargs] Hr Hslot Hvector Hnext").
  Qed.
End Guard.
