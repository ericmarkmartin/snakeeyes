From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary TwoArgs BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells ByteArrayConcatFrame BytesConcatFrame.

Local Open Scope string_scope.

Definition bc_copy_blocks e s :=
  indexed_blocks (bc_copy_body e) "a" "b" (ac_a s) (ac_b s) [ac_result s; ac_va s; ac_vb s].

Ltac bc_copy_jump :=
  ac_jump; try rewrite (proj1 bc_layout); try rewrite (proj1 (proj2 bc_layout)).

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_bc_copy_frame api e p q Φ :
    fntbl_entry api (bc_copy_body e) -∗
    (∀ s, pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
      ac_result s ↦|void*| -∗ view_space (ac_va s) -∗ view_space (ac_vb s) -∗
      WPs Goto "#0" {{ bc_copy_blocks e s, ac_post s Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_pair_frame (bc_copy_body e) "a" "b" _ _ _ _ eq_refl eq_refl with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|c [|u [|v [|? ?]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hc & Hu & Hv & _)".
    iPoseProof ("Hbody" $! (ArrayConcatFrame a b c u v)
      with "[$Ha] [$Hb] Hc Hu Hv") as "Hdo"; [done|done|].
    iApply (wps_wand with "Hdo"). iIntros (r) "(Ha & Hb & Hc & Hu & Hv & Hpost)".
    rewrite /pair_post /indexed_locals /view_space /=. by iFrame.
  Qed.
End Frame.
