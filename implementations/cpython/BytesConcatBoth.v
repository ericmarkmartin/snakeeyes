From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells ByteArrayConcatFrame
  ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatDone
  ByteArrayConcatSum BytesConcatFrame BytesConcatPair BytesConcatDone BytesConcatAllocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Both.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition bc_combined e s Φ :=
    (∃ n m, ac_length (ac_va s) (Z.of_nat n) ∗ ac_length (ac_vb s) (Z.of_nat m) ∗
      if bool_decide (Z.of_nat (n + m) > max_int i64) then
        ac_length (ac_va s) (Z.of_nat n) -∗ ac_length (ac_vb s) (Z.of_nat m) -∗
        WP Call (Val (ac_oom (bc_buffers e))) [] {{ _, ac_done (bc_buffers e) s (Φ (val_of_loc NULL_loc)) }}
      else bc_request e s n m Φ)%I.

  Lemma wps_bc_combined e s p q Φ :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
    pointer_word (ac_result s) NULL_loc -∗ bc_combined e s Φ -∗
    WPs Goto "#3" {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hd Hboth".
    iDestruct "Hboth" as (n m) "(Hleft & Hright & Hbranch)".
    bc_copy_jump. wps_bind. iApply (wp_ac_overflow with "Hleft Hright").
    iIntros "Hleft Hright". case_bool_decide as Hlimit.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (ac_initial with "Ha Hb Hd") as "Hlocals".
      bc_copy_jump. wps_bind. iApply (wp_wand with "(Hbranch Hleft Hright)"). iIntros (r) "Hdone".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_bc_done with "Hlocals Hdone").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. bc_copy_jump.
      iPoseProof (forget_word with "Ha") as "Ha". iPoseProof (forget_word with "Hb") as "Hb".
      iPoseProof (forget_word with "Hd") as "Hd".
      iApply (wps_bc_allocate with "Ha Hb Hd Hleft Hright Hbranch"). lia.
  Qed.
End Both.
