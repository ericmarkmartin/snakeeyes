From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeStart NativeAdequacy NativeStackStorage NativeActivation.

(* Pending returns can be checked using the same rules as ReturnS.
   Frame resources are disjoint from those supplied to the callee.
   The logical update witnesses possible frees in the actual final
   heap. The machine will perform them when it resumes the callers. *)
Lemma observe_unwind `{!heapG Σ} slots φ v :
  protected_slots slots -∗ observe_state φ v -∗ observe_state (unwinds slots φ) v.
Proof.
  iIntros "Hslots Hobs" (τ) "[Hheap Hfn]". iApply bupd_elim.
  iMod (heap_free_blocks_upd _ _ _ with "Hslots Hheap") as (hs Hfree) "Hheap".
  iDestruct ("Hobs" $! (entry_state τ hs) with "[$Hheap $Hfn]") as %Hφ.
  iModIntro. iPureIntro. by exists hs.
Qed.

Lemma stacked_activation base h slots :
  stacked base h slots -> activation base h (unwinds slots).
Proof.
  intros H Σ G. iIntros "Hheap".
  iMod (protect_stack _ _ _ H with "Hheap") as "[$ Hslots]". iModIntro.
  iIntros (φ v) "Hobs". by iApply (observe_unwind with "Hslots Hobs").
Qed.

Theorem stacked_adequacy Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state)
    base kind ls vs start slots φ :
  heap_state_invariant base ->
  alloc_new_blocks base kind ls vs start ->
  stacked start (st_heap σ) slots ->
  (∀ `{!refinedcG Σ}, native_blocks kind ls vs -∗ native_functions_at (st_fntbl σ) -∗
    WP e {{ observe_state φ }}) ->
  adequate (Λ:=c_lang) NotStuck e σ (unwinds slots φ).
Proof.
  intros Hbase Ha Hstack Hwp.
  exact (activation_adequacy Σ e σ base kind ls vs start _ φ Hbase Ha
    (stacked_activation _ _ _ Hstack) Hwp).
Qed.
