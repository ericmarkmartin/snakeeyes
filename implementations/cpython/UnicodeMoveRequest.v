From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen TruthOps
  UnicodeAllocation UnicodeMoveFrame UnicodeMoveGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition um_realloc_code e (a b : loc) :=
  (UnOp (CastOp PtrOp) PtrOp (Call (Val (um_realloc e)) [@{expr}
    use{PtrOp} (Val a); UnOp (CastOp (IntOp u64)) (IntOp i64)
      (use{IntOp i64} (Val b))]))%E.

Section Reallocate.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ) (K : loc -> iProp Σ).

  Definition um_request e p size R K :=
    (∀ v, ⌜val_to_Z v u64 = Some size⌝ -∗
       WP call_index (um_realloc e) p v {{ unicode_space R K }})%I.

  Lemma wp_um_realloc e a b p size R K Φ :
    size ∈ size_t ->
    pointer_word a p -∗ integer_field b i64 size -∗ um_request e p size R K -∗
    (∀ v, pointer_word a p -∗ b ↦|it_layout i64| -∗ unicode_space R K v -∗ Φ v) -∗
    WP um_realloc_code e a b {{ Φ }}.
  Proof.
    iIntros (Hsize) "Ha Hb Halloc Hnext". rewrite /um_realloc_code.
    iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply wp_operand. iApply (wp_read_integer with "Hb"). iIntros (z Hz) "Hb".
    iDestruct (forget_integer with "Hb") as "Hb".
    iApply (wp_integer_cast _ _ _ _ _ Hz Hsize). iIntros (u Hu).
    iApply (wp_wand with "(Halloc [])"); first done.
    iIntros (v) "Hreply".
    iAssert (⌜∃ r, val_to_loc v = Some r⌝)%I as %[r Hr].
    { iDestruct "Hreply" as "[[%Hnull _]|Hok]".
      - iPureIntro. by exists NULL_loc.
      - iDestruct "Hok" as (q [-> Hnz]) "_".
        iPureIntro. exists q. apply val_to_of_loc. }
    iApply (wp_cast_loc _ _ _ _ Hr). iNext. by iApply ("Hnext" with "Ha Hb Hreply").
  Qed.

  Lemma wps_um_request e s p n size R K Φ :
    size ∈ size_t ->
    um_sized s p n size -∗ um_request e p size R K -∗
    ((um_saved s p n -∗ R -∗ WPs Goto "#9" {{ um_blocks e s, um_post s Φ }}) ∧
     (∀ r, ⌜r ≠ NULL_loc⌝ -∗ um_args s p n -∗ um_sizes s -∗
       um_trace s ↦|void*| -∗ um_hook_data s ↦|void*| -∗ um_copy s ↦|void*| -∗
       pointer_word (um_fresh s) r -∗ K r -∗
       WPs Goto "#8" {{ um_blocks e s, um_post s Φ }})) -∗
    WPs Goto "#7" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros (Hsize) "([Hp Hn] & (Ht & Hd & Hc & Hr) & Hb & Hh & Hw) Halloc Hnext".
    indexed_jump. wps_bind.
    iApply (wp_um_realloc _ _ _ _ _ _ _ _ Hsize with "Hp Hb Halloc").
    iIntros (v) "Hp Hb Hspace". iApply (wps_unicode_space with "Hr Hspace"). iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "Hr HR".
      by iApply ("Hfail" with "[$Hp $Hn $Ht $Hd $Hc $Hr $Hb $Hh $Hw] HR").
    - iDestruct "Hnext" as "[_ Hnext]". iIntros (r [Hnz Hr]) "Hr HK". indexed_jump.
      by iApply ("Hnext" $! r with "[] [$Hp $Hn] [$Hb $Hh $Hw] Ht Hd Hc [$Hr] HK").
  Qed.
End Reallocate.
