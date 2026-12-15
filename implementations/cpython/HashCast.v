From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Integer Number HashInteger.
From SnakeEyes.CAPI Require Import Unary Exception Integer Stack.
From SnakeEyes.CPython Require Import HashSlotFrame HashCondition HashRemap HashFallback.

Local Open Scope string_scope.

Section Cast.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable domain : hash_domain (max_int ssize_t).
  Variable model : hash_validation W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : hash_symbols.

  (* Clearing an exception can run user code. For this surviving owned
     integer the implementation must justify its unchanged payload and
     the behavior of the direct PyLong_Type hash slot in the new world. *)
  Definition cast_recovery : iProp Σ :=
    (□ ∀ r obj n w why e mid after,
      ⌜hash_payload model w obj = Some n⌝ -∗
      ⌜as_ssize (max_int ssize_t) (Some n) = Raised why⌝ -∗
      ⌜cast_failure model why w e mid⌝ -∗ ⌜clear_cast model e mid after⌝ -∗
      owned r obj -∗ runtime after None -∗
      ⌜hash_payload model after obj = Some n⌝ ∗
      fallback_call env r (hash_Z (integer_hash domain n)) (owned r obj ∗ runtime after None))%I.

  Definition hash_cast_entries : iProp Σ :=
    (as_ssize_spec (hash_payload model) (cast_failure model) runtime owned (hs_as_ssize env) ∗
     occurred_spec runtime class (hs_occurred env) ∗ indicator_safe runtime class ∗
     clear_spec runtime (clear_cast model) (hs_clear env) ∗ cast_recovery)%I.

  Definition cast_continuation r obj n w Φ :=
    (∀ h mid, ⌜cast_hash domain model obj n w (Returned h) mid⌝ -∗
       owned r obj -∗ runtime mid None -∗ hash_cleanup (hs_decref env) r (hash_Z h) Φ)%I.

  Lemma wp_hash_overflow_cleanup r obj n w why e mid Φ :
    hash_payload model w obj = Some n ->
    as_ssize (max_int ssize_t) (Some n) = Raised why ->
    cast_failure model why w e mid ->
    clear_spec runtime (clear_cast model) (hs_clear env) -∗ cast_recovery -∗
    owned r obj -∗ runtime mid (Some e) -∗ cast_continuation r obj n w Φ -∗
    overflow_cleanup env r Φ.
  Proof.
    iIntros (Hn Hcast Hfailure) "#Hclear #Hrecover Hr Hw Hnext".
    iApply (wp_wand with "(Hclear Hw)"). iIntros (v) "H".
    iDestruct "H" as (after Hcleared) "Hw".
    iDestruct ("Hrecover" $! r obj n w why e mid after with "[] [] [] [] Hr Hw")
      as "[%Hpayload H]"; [done|done|done|done|].
    iDestruct "H" as (target) "[Hfield Hcall]".
    iExists (integer_hash domain n), target. iFrame "Hfield". iIntros "Hfield".
    iApply (wp_wand with "(Hcall Hfield)"). iIntros (u) "($ & Hr & Hw)".
    iApply ("Hnext" with "[] Hr Hw"). iPureIntro. rewrite /cast_hash Hcast.
    by exists e, mid.
  Qed.

  Theorem wps_hash_cast f r obj n w Φ :
    has_layout_loc (hs_result f) void* -> hash_payload model w obj = Some n ->
    hash_cast_entries -∗ owned r obj -∗ runtime w None -∗
    slot_idle f -∗ hs_result f ↦ val_of_loc r -∗ hs_value f ↦|it_layout ssize_t| -∗
    cast_continuation r obj n w Φ -∗
    WPs Goto "#4" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Hr Hpayload) "(#Hcast & #Hprobe & #Hsafe & #Hclear & #Hrecover)
      Howned Hw Hidle Hr Hh Hnext".
    hash_slot_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Hr with "Hr"). iIntros "Hr".
    iApply (wp_wand with "(Hcast Howned Hw)"). iIntros (v) "[Howned Hstatus]".
    iEval (rewrite Hpayload) in "Hstatus".
    destruct (as_ssize (max_int ssize_t) (Some n)) as [size|why] eqn:Hcast.
    - iDestruct "Hstatus" as "[%Hv Hw]".
      iApply (wps_store _ _ _ (IntOp ssize_t) with "Hh"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hh) "Hh". wps_bind.
      iApply (wp_hash_overflow _ _ _ _ _ _ _ _ _ Hh Hv
        with "Hprobe Hsafe Hw Hh"); first done.
      iIntros "Hw Hh". iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      hash_slot_jump. iApply (wps_remap_hash _ _ _ _ _ _ Hr Hh Hv with "Hidle Hr Hh").
      iApply ("Hnext" $! (remap domain size) w with "[] Howned Hw").
      iPureIntro. by rewrite /cast_hash Hcast.
    - iDestruct "Hstatus" as "[%Hv H]". iDestruct "H" as (e mid He) "Hw".
      iApply (wps_store _ _ _ (IntOp ssize_t) with "Hh"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hh) "Hh". wps_bind.
      iApply (wp_hash_overflow _ _ _ _ _ _ _ _ _ Hh Hv
        with "Hprobe Hsafe Hw Hh"); first done.
      iIntros "Hw Hh". iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (forget_int _ _ _ _ Hh Hv with "Hh") as "Hh".
      iApply (wps_hash_fallback _ _ _ _ Hr with "Hidle Hr Hh").
      by iApply (wp_hash_overflow_cleanup _ _ _ _ _ _ _ _ Hpayload Hcast He
        with "Hclear Hrecover Howned Hw Hnext").
  Qed.
End Cast.
