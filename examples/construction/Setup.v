From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Stack StackThree Branch IntBranch Binding CheckedPointer.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Ltac setup_jump :=
  iApply wps_goto; [by rewrite /three_local_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Local Ltac setup_success :=
  iApply (wp_wand with "H"); iIntros (?) "[% H]";
  iApply (wp_int_lt _ _ _ 0 0); [done|done|]; iNext;
  iApply (wps_if _ _ _ _ _ _ _ 0); [done|];
  setup_jump; setup_jump.

Section Setup.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition observe_replace retain fill p q Φ : iProp Σ :=
    (WP call_ptr retain q {{ v, ⌜v = val_of_loc q⌝ ∗
       WP call_three fill p (i2v 0 i64) q {{ Φ }} }})%I.

  (* Each continuation must prove the next call in the state actually
     returned by the preceding one. In particular the first fill steals
     the capsule, so the subsequent setter must use a valid borrow. *)
  Definition observe_install_with (ok : val -> Prop) setctx arm retain fill observer p q cell capsule Φ : iProp Σ :=
    (WP call_pair setctx capsule cell {{ rc, ⌜ok rc⌝ ∗
      WP call_three fill p (i2v 0 i64) capsule {{ rc, ⌜ok rc⌝ ∗
        WP call_pair arm capsule observer {{ rc, ⌜ok rc⌝ ∗
          observe_replace retain fill p q Φ }} }} }})%I.

  Definition observe_install := observe_install_with (λ rc, rc = i2v 0 i32).
  Definition checked_install := observe_install_with (λ rc, val_to_Z rc i32 = Some 0).

  Definition observe_create make setctx arm retain fill observer p q cell Φ : iProp Σ :=
    (WP call_three make p (val_of_loc NULL_loc) NULL_loc {{ v,
      ∃ capsule, ⌜v = val_of_loc capsule⌝ ∗ wp_if_precond capsule ∗
        ((⌜capsule = NULL_loc⌝ ∗ Φ (i2v (-1) i32)) ∨
          (⌜capsule.2 ≠ 0⌝ ∗ observe_install setctx arm retain fill observer p q cell capsule Φ)) }})%I.

  Theorem wp_setup_checked client make setctx arm drop retain fill observer p q cell Φ :
    fntbl_entry client (impl_client_observed_fill make setctx arm drop retain fill observer) -∗
    WP call_three make p (val_of_loc NULL_loc) NULL_loc {{ on_pointer (Φ (i2v (-1) i32))
      (λ r, checked_install setctx arm retain fill observer p q cell r Φ) }} -∗
    WP call_three client p (val_of_loc q) cell {{ Φ }}.
  Proof.
    iIntros "Hfn H".
    iApply (wp_three_local (void*) "receiver" "value" "cell" "capsule" with "Hfn"); [done|done|done|].
    iIntros (a b c m Ha Hb Hc) "Ha Hb Hc Hm". setup_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    do 2 (iApply @wp_value; simpl).
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wps_pointer_branch with "Hm H"). iSplit.
    - iIntros "Hm H".
      setup_jump. setup_jump. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
      iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
      by iFrame.
    - iIntros (r Hm) "Hm H". setup_jump.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc". setup_success.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm". setup_success.
      wps_bind. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iApply @wp_value. simpl. setup_success.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply @wp_value. simpl.
      iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "H"). iIntros (u) "[-> H]".
      iApply (wp_wand with "H"). iIntros (rc) "H".
      iApply wps_return.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
      iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
      iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm". by iFrame.
  Qed.

  Theorem wp_setup_calls client make setctx arm drop retain fill observer p q cell Φ :
    fntbl_entry client (impl_client_observed_fill make setctx arm drop retain fill observer) -∗
    observe_create make setctx arm retain fill observer p q cell Φ -∗
    WP call_three client p (val_of_loc q) cell {{ Φ }}.
  Proof.
    iIntros "Hfn H". iApply (wp_setup_checked with "Hfn").
    iApply (wp_wand with "H"). iIntros (v) "(%r & -> & Htest & [[-> H]|[%Hnz H]])".
    - iLeft. iFrame "H". iPureIntro. apply val_to_of_loc.
    - iRight. iExists r. iFrame "Htest". iSplit; first by rewrite /pointer_value val_to_of_loc.
      do 3 (iApply (wp_wand with "H"); iIntros (?) "[-> H]"; iSplit; first done). done.
  Qed.
End Setup.
