From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeCells NativeInitialize
  NativeAdequacy NativeTable NativeFraming NativeFrozen NativeInspect NativeActivation
  NativeUnchanged.

(* A field returned by a callee can have new contents. Its location,
   byte length and allocation identity must still match the loan.
   The frame contains everything outside that range. *)
Lemma restore_patch h l old value t :
  length value = length old ->
  stack_bytes l old 0 h.(hs_heap) ->
  stack_bytes l value 0 t.(hs_heap) ->
  extends_heap (cut_frozen h l old) t ->
  extends_heap (local_update h l old value) t.
Proof.
  intros Hlen (i & Hi & Hbefore) (j & Hj & Hafter) (Hrest & Hids & Hv).
  rewrite Hi in Hj. injection Hj as <-.
  split; last done. rewrite map_subseteq_spec. intros p c.
  cbn [local_update hs_heap]. unfold heap_upd.
  destruct (decide (l.2 ≤ p < l.2 + length old)) as [Hp|Hp].
  - have Hnew : l.2 ≤ p < l.2 + length value by lia.
    rewrite (heap_update_lookup_in_range _ _ _ _ _ _ Hnew)
      (heap_update_lookup_in_range _ _ _ _ _ _ Hp) (Hbefore _ Hp).
    by intros [= <-]; apply Hafter.
  - have Hout : p < l.2 ∨ l.2 + length old ≤ p by lia.
    have Hnew : p < l.2 ∨ l.2 + length value ≤ p by lia.
    rewrite (heap_update_lookup_not_in_range _ _ _ _ _ _ Hnew)
      (heap_update_lookup_not_in_range _ _ _ _ _ _ Hout).
    intros H. rewrite map_subseteq_spec in Hrest.
    apply Hrest. cbn [cut_frozen hs_heap]. by rewrite cut_bytes_outside.
Qed.

Section Inspect.
  Context `{!heapG Σ}.

  Lemma observe_patch h l old value result :
    length value = length old -> stack_bytes l old 0 h.(hs_heap) ->
    l ↦ value -∗ frozen_cells (cut_frozen h l old) -∗
    observe_state (keeps_base (local_update h l old value)) result.
  Proof.
    iIntros (Hlen Hbefore) "Hfield Hrest". iIntros (τ) "[Hheap _]".
    iDestruct (inspect_private with "Hheap Hfield") as %Hafter.
    iDestruct (observe_frozen with "Hheap Hrest") as %Hmore.
    iPureIntro. exact (restore_patch _ _ _ _ _ Hlen Hbefore Hafter Hmore).
  Qed.
End Inspect.

(* Observe the very same write at the end of the setter and after
   all suspended returns. The two observations can share the loan
   because only one is requested at a time from the Iris proof. *)
Theorem activation_patch e σ base l old value next reply :
  heap_state_invariant base ->
  activation base σ.(st_heap) next ->
  heap_state_loc_in_bounds l (length old) base ->
  stack_bytes l old 0 base.(hs_heap) -> length value = length old ->
  (∀ `{!refinedcG nativeΣ}, native_functions_at σ.(st_fntbl) -∗
    frozen_cells (cut_frozen base l old) -∗ l ↦ old -∗
    WP e {{ _, l ↦ value ∗ frozen_cells (cut_frozen base l old) }}) ->
  adequate (Λ:=c_lang) NotStuck e σ
    (λ _ τ, τ.(st_fntbl) = σ.(st_fntbl) ∧
      extends_heap (local_update base l old value) τ.(st_heap) ∧
      next (keeps_base (local_update base l old value)) reply τ).
Proof.
  intros Hvalid Hactive Hb Hbytes Hlen Hwp. apply adequate_table.
  eapply (native_adequacy_with nativeΣ e σ (λ H,
    (@native_functions_at nativeΣ H σ.(st_fntbl) ∗ @resumption nativeΣ H next ∗
      @frozen_cells nativeΣ H base)%I)).
  - iMod (initialize_frozen nativeΣ (entry_state σ base) Hvalid)
      as (G) "([Hheap Hfn] & Hprev & Htable)".
    iMod (Hactive _ G with "Hheap") as "[Hheap Hresume]".
    iExists G. by iFrame.
  - intros G. iIntros "(Htable & Hresume & Hprev)".
    iDestruct (frozen_take _ _ _ Hb Hbytes with "Hprev") as "(Hfield & Hrest & _)".
    iApply (wp_wand with "[Htable Hfield Hrest]").
    { by iApply (Hwp G with "Htable Hrest Hfield"). }
    iIntros (v) "[Hfield Hrest]".
    iPoseProof (observe_patch _ _ _ _ reply Hlen Hbytes with "Hfield Hrest") as "Hobs".
    iIntros (τ) "Hτ". rewrite bi.pure_and. iSplit.
    + by iApply "Hobs".
    + by iApply ("Hresume" with "Hobs Hτ").
Qed.
