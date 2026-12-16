From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory Stack Branch Ssize.
From SnakeEyes.CPython Require Import Fields MemoryGC ListSlots ListPreallocateArithmetic.

Local Open Scope Z_scope.

Definition exact_malloc (api b : loc) :=
  IfE (IntOp i32) (exact_limit b)
    (UnOp (CastOp $ PtrOp) PtrOp (Val (val_of_loc NULL_loc)))
    (UnOp (CastOp $ PtrOp) PtrOp (Call (Val api) [exact_bytes b])).

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition preallocated base m :=
    if decide (base = NULL_loc) then emp%I else list_slots token base [] m.

  (* The macro's size guard precedes multiplication and bypasses
     PyMem_Malloc if the byte count exceeds PY_SSIZE_T_MAX. *)
  Lemma wp_exact_malloc api b u m (Φ : val -> iProp Σ) :
    has_layout_loc b (it_layout i64) -> val_to_Z u i64 = Some m -> 0 < m ≤ max_int i64 ->
    malloc_api (aligned_ticket token) MemDomain api -∗ b ↦ u -∗
    (∀ v base, ⌜val_to_loc v = Some base⌝ -∗ b ↦ u -∗ preallocated base m -∗ Φ v) -∗
    WP exact_malloc api b {{ Φ }}.
  Proof.
    iIntros (Hb Hu Hm) "#Hmalloc Hb HΦ".
    have Hrange : m ∈ u64.
    { change (0 < m ≤ 2^63-1) in Hm. change (0 ≤ m ≤ 2^64-1). lia. }
    rewrite /exact_malloc. set check := exact_limit b. wp_bind. subst check.
    iApply (wp_exact_limit _ _ _ _ Hb Hu Hrange with "Hb"). iIntros "Hb".
    destruct (decide (m > max_int i64 / 8)) as [Hbig|Hsmall].
    - rewrite bool_decide_true; last done. iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply (wp_cast_loc _ _ _ _ (val_to_of_loc NULL_loc)). iNext.
      iApply ("HΦ" $! _ NULL_loc with "[] Hb []"); first by iPureIntro; apply val_to_of_loc.
      by rewrite /preallocated decide_True.
    - rewrite bool_decide_false; last done. iApply (wp_if_int _ _ _ _ _ 0); first done.
      have Hbytes : m*8 ∈ u64.
      { change (0 ≤ m*8 ≤ 2^64-1). change (¬ m > (2^63-1) / 8) in Hsmall. lia. }
      iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_exact_bytes _ _ _ _ Hb Hu Hrange Hbytes with "Hb").
      iIntros (v Hv) "Hb".
      iPoseProof ("Hmalloc" $! v (m*8)%Z with "[]") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (r) "Hr".
      iDestruct "Hr" as (base Hr) "Hresult".
      iApply (wp_cast_loc _ _ _ _ Hr). iNext.
      iApply ("HΦ" $! _ base with "[] Hb"); first done.
      rewrite /preallocated. case_decide; first done.
      iDestruct "Hresult" as "[%Hnull|Hdata]"; first done.
      iDestruct "Hdata" as (data [_ [_ [Hlen _]]]) "Hdata".
      iExists (Some data). iFrame. iPureIntro. split; first (simpl; lia).
      split; [done|by exists data].
  Qed.
End Allocate.
