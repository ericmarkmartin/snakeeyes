From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ASCIIPrefix ASCIIMemory UnicodeByteGuard.

Local Open Scope Z_scope.

(* An unaligned input ending at or before the first aligned address
   does not even evaluate the word-loop guard. Otherwise the largest
   speculative pointer is one word past the last aligned cursor in
   the ASCII prefix, even if the cursor is exactly at the end. *)
Definition ub_short (p : loc) bs :=
  p.2 mod 8 ≠ 0 ∧ p.2 mod 8 + scan_size bs ≤ 8.

Definition ub_room (p : loc) bs (n : nat) :=
  ub_short p bs ∨ 8 * ((p.2 + scanned bs) / 8 + 1) ≤ p.2 + Z.of_nat n.

Section Limits.
  Context `{!refinedcG Σ}.

  Lemma ub_ready_short p bs : ub_short p bs -> ⊢ ub_ready p bs.
  Proof.
    intros [Ha Hbound]. iIntros "!>" (hd tl (-> & _ & Hne & Halign)).
    rewrite scan_size_app in Hbound.
    have Hpos : 0 < scan_size tl by destruct tl; [done|unfold scan_size; simpl; lia].
    have Hlo : 0 ≤ scan_size hd by unfold scan_size; lia.
    change ((p.2 + scan_size hd) mod 8 = 0) in Halign.
    have := Z.mod_pos_bound p.2 8 ltac:(lia).
    rewrite -Z.add_mod_idemp_l // Z.mod_small in Halign; lia.
  Qed.

  Lemma ub_ready_bound p bs n :
    ub_room p bs n -> loc_in_bounds p n -∗ ub_ready p bs.
  Proof.
    iIntros ([Hshort|Hlimit]) "#Hb".
    - by iApply ub_ready_short.
    - iApply ub_ready_from_scan. by iApply (block_scan _ _ _ Hlimit with "Hb").
  Qed.

  (* Directly reuse a read-only span when the checked bound fits
     within that span. In this case no tail padding is borrowed. *)
  Lemma ub_ready_local q R p bs :
    ub_room p bs (length bs) -> scan_view_at q R p bs -∗ R -∗ ub_ready p bs.
  Proof.
    iIntros (Hroom) "#Hview HR". iDestruct (scan_view_bounds_at with "Hview HR") as "#Hb".
    by iApply (ub_ready_bound _ _ _ Hroom with "Hb").
  Qed.
End Limits.
