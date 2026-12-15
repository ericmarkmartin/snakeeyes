From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReferenceWrappers GCControlState GCCollectFrame.

Local Open Scope Z_scope.

Section Calls.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The driver receives the last generation and the manual reason.
     The original exception bytes survive the entire call, including
     either representation of a null pointer. *)
  Definition manual_call d (t : loc) (x : val) Φ : iProp Σ :=
    (∀ generation reason, ⌜val_to_Z generation i32 = Some 2⌝ -∗
      ⌜val_to_Z reason u32 = Some 2⌝ -∗
      WP Call (Val (collect_main d)) [Val t;Val generation;Val reason] {{ n,
        ⌜is_Some (val_to_Z n i64)⌝ ∗
        WP Call (Val (restore_error d)) [Val t;Val x] {{ _, Φ n }} }})%I.

  Definition save_and_run d t Φ : iProp Σ :=
    (WP call_ptr (save_error d) t {{ x,
      ⌜is_Some (val_to_loc x)⌝ ∗ manual_call d t x Φ }})%I.

  Lemma wps_collect_enabled e d t Φ :
    save_and_run d t Φ -∗ collect_branch e d t true Φ.
  Proof.
    iIntros "Hcall" (f Ht) "Ht Hs Hn Hx". collect_jump. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_wand with "Hcall"). iIntros (x) "[%Hx Hcycle]".
    iApply (wps_store _ _ _ PtrOp with "Hx"); first exact (val_to_loc_length _ Hx).
    destruct Hx as [p Hptr]. iIntros (Hx) "Hx". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_int_arithop _ _ _ _ 3 1 2); [done|done|done|done|]. iIntros (g Hg). iNext.
    iApply (wp_cast_int _ _ (i2v 2 u32) 2); [done|done|]. iNext.
    iPoseProof ("Hcycle" $! g (i2v 2 u32) with "[] []") as "Hcall";
      [by iPureIntro; eapply val_to_of_Z|done|].
    iApply (wp_wand with "Hcall"). iIntros (n) "[%Hnum Hrestore]".
    destruct Hnum as [count Hcount].
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hcount).
    iIntros (Hn) "Hn". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_reference_load _ _ _ _ Hx Hptr with "Hx"). iIntros "Hx".
    iApply (wp_wand with "Hrestore"). iIntros (r) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hn Hcount with "Hn"). iIntros "Hn".
    iApply wps_return.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_int _ _ _ _ Hn Hcount with "Hn") as "Hn".
    iPoseProof (forget_reference _ _ _ Hx Hptr with "Hx") as "Hx". by iFrame.
  Qed.
End Calls.
