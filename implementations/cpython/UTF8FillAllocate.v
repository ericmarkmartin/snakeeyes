From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell TruthOps WideCharRow
  UnicodeNew UnicodeAllocation UTF8FillFrame.

Local Open Scope Z_scope.

Definition cache_request e (a : loc) :=
  UnOp (CastOp PtrOp) PtrOp (Call (Val (fe_malloc e))
    [UnOp (CastOp (IntOp u64)) (IntOp i64) (wchar_count a)]).

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition cache_room (n : nat) k :=
    (token MemDomain k (S n) ∗ ∃ old, ⌜length old = n⌝ ∗
       k ↦ old ∗ (k +ₗ Z.of_nat n) ↦|it_layout u8|)%I.

  Lemma cache_room_split n k bytes :
    length bytes = S n -> token MemDomain k (S n) -∗ k ↦ bytes -∗ cache_room n k.
  Proof.
    iIntros (Hsize) "$ Hbytes".
    have Hpre : length (take n bytes) = n by rewrite length_take; lia.
    iAssert (k ↦ (take n bytes ++ drop n bytes))%I with "[Hbytes]" as "Hsplit".
    { by rewrite take_drop. }
    rewrite heap_mapsto_app Hpre. iDestruct "Hsplit" as "[Hdata Hzero]".
    iExists (take n bytes). iFrame "Hdata". iSplit; first done.
    iExists (drop n bytes). iFrame. iPureIntro. split; last by apply has_layout_loc_1.
    change (length (drop n bytes) = 1%nat). rewrite length_drop. lia.
  Qed.

  Lemma wp_cache_allocate e a n (Φ : val -> iProp Σ) :
    Z.of_nat n < max_int i64 ->
    malloc_api token MemDomain (fe_malloc e) -∗ integer_field a i64 (Z.of_nat n) -∗
    (∀ v, integer_field a i64 (Z.of_nat n) -∗
      unicode_space emp (cache_room n) v -∗ Φ v) -∗
    WP cache_request e a {{ Φ }}.
  Proof.
    iIntros (Hn) "#Hmalloc Hn Hnext".
    rewrite /cache_request. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_wchar_count _ _ _ Hn with "Hn"). iIntros (u Hu) "Hn".
    have Hcast : Z.of_nat n + 1 ∈ u64.
    { change (Z.of_nat n < 9223372036854775807) in Hn.
      change (0 ≤ Z.of_nat n + 1 ≤ 18446744073709551615). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hu Hcast). iIntros (v Hv).
    iPoseProof ("Hmalloc" $! v (Z.of_nat n + 1)%Z with "[//]") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(%k & %Hr & Hspace)".
    iApply (wp_cast_loc _ _ _ _ Hr). iNext. iApply ("Hnext" with "Hn").
    iDestruct "Hspace" as "[->|Hspace]".
    - iLeft. by iSplit.
    - iDestruct "Hspace" as (bytes [Hnz [_ [Hsize _]]]) "[Htoken Hbytes]".
      change (Z.of_nat (length bytes) = Z.of_nat n + 1) in Hsize.
      have Hlen : length bytes = S n by lia.
      destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
      iRight. iExists k. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      rewrite Hlen. by iApply (cache_room_split _ _ _ Hlen with "Htoken Hbytes").
  Qed.
End Allocate.
