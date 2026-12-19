From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeStart NativeReturn NativeLocals NativeAdequacy
  NativeStackStorage NativeInspect NativeFraming.

(* A suspension can include work after reentry, such as saving the
   reply and checking its exception indicator. The callee's theorem
   may observe its own object in the heap after these callers resume.
   The order of composition is from the outer frame inward. *)
Definition observation_rule := (val -> state -> Prop)%type.
Definition return_rule := (observation_rule -> observation_rule)%type.

Definition resumption `{!heapG Σ} (next : return_rule) : iProp Σ :=
  (∀ φ v, observe_state φ v -∗ observe_state (next φ) v)%I.

Definition activation (base current : heap_state) (next : return_rule) : Prop :=
  ∀ Σ (H : heapG Σ), @heap_state_ctx Σ H base ==∗
    @heap_state_ctx Σ H current ∗ @resumption Σ H next.

Lemma activated_valid base h next :
  heap_state_invariant base -> activation base h next -> heap_state_invariant h.
Proof.
  intros Hinv H. apply (inspect_valid _ _ Hinv). intros G.
  iIntros "Hbase". iMod (H _ G with "Hbase") as "[(% & _) _]". done.
Qed.

Lemma no_activation base : activation base base (λ φ, φ).
Proof. intros Σ G. iIntros "$ !>". by iIntros (φ v) "$". Qed.

Lemma compose_activation base h top outer inner :
  activation base h outer -> activation h top inner ->
  activation base top (λ φ, inner (outer φ)).
Proof.
  intros Hout Hin Σ G. iIntros "Hbase".
  iMod (Hout _ G with "Hbase") as "[Hh Hout]".
  iMod (Hin _ G with "Hh") as "[$ Hin]".
  iModIntro. iIntros (φ v) "Hpost". iApply "Hin". by iApply "Hout".
Qed.

Definition after_release rf (φ : observation_rule) v σ :=
  ∃ τ, released rf σ τ ∧ φ v τ.

Lemma observe_release `{!heapG Σ} rf :
  protected_slots rf.(rf_locs) -∗ resumption (after_release rf).
Proof.
  iIntros "Hslots". iIntros (φ v) "Hobs". iIntros (τ) "[Hheap Hfn]". iApply bupd_elim.
  iMod (heap_free_blocks_upd _ _ _ with "Hslots Hheap") as (hs Hfree) "Hheap".
  iDestruct ("Hobs" $! (entry_state τ hs) with "[$Hheap $Hfn]") as %Hφ.
  iModIntro. iPureIntro. exists (entry_state τ hs). by split; first split.
Qed.

Lemma activate_release h top rf :
  stacked h top rf.(rf_locs) -> activation h top (after_release rf).
Proof.
  intros H Σ G. iIntros "Hheap". iMod (protect_stack _ _ _ H with "Hheap") as "[$ H]".
  iModIntro. by iApply observe_release.
Qed.

(* The base below the callee's private blocks stays framed. The two
   observations apply to the same completed path. They may concern
   different values, for example a setter that returns void and an
   outer call that returns NULL to propagate the exception. *)
Theorem borrowed_observations Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state)
    base kind ls vs start next φ ψ (reply : val -> val) :
  heap_state_invariant base ->
  alloc_new_blocks base kind ls vs start ->
  activation start (st_heap σ) next ->
  (∀ `{!refinedcG Σ}, native_blocks kind ls vs -∗ native_functions_at (st_fntbl σ) -∗
    frozen_cells base -∗
    WP e {{ v, (observe_state φ v ∧ observe_state ψ (reply v)) ∗ frozen_cells base }}) ->
  adequate (Λ:=c_lang) NotStuck e σ (λ v τ, φ v τ ∧ next ψ (reply v) τ ∧ extends_heap base τ.(st_heap)).
Proof.
  intros Hbase Ha Hact Hwp.
  eapply (native_adequacy_with Σ e σ (λ H, (@native_blocks Σ H kind ls vs ∗
    @native_functions_at Σ H (st_fntbl σ) ∗ @resumption Σ H next ∗ @frozen_cells Σ H base)%I)).
  - iMod (initialize_frozen Σ (entry_state σ base) Hbase)
      as (H) "([Hheap Hfn] & Hprev & Htable)".
    iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Ha with "Hheap") as "[Hheap Hblocks]".
    iMod (Hact _ H with "Hheap") as "[Hheap Hresume]".
    iExists H. by iFrame.
  - intros G. iIntros "(Hblocks & Htable & Hresume & Hprev)".
    iPoseProof (Hwp G with "Hblocks Htable Hprev") as "Hwp".
    iApply (wp_wand with "Hwp"). iIntros (v) "[Hobs Hprev]".
    iIntros (τ) "Hτ". rewrite bi.pure_and.
    iSplit.
    { iDestruct "Hobs" as "[Hhere _]". by iApply "Hhere". }
    rewrite bi.pure_and. iSplit.
    { iDestruct "Hobs" as "[_ Hlater]". by iApply ("Hresume" with "Hlater Hτ"). }
    iDestruct "Hτ" as "[Hheap _]". by iApply (observe_frozen with "Hheap Hprev").
Qed.

Theorem independent_observations Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state)
    base kind ls vs start next φ ψ (reply : val -> val) :
  heap_state_invariant base ->
  alloc_new_blocks base kind ls vs start ->
  activation start (st_heap σ) next ->
  (∀ `{!refinedcG Σ}, native_blocks kind ls vs -∗ native_functions_at (st_fntbl σ) -∗
    WP e {{ v, observe_state φ v ∧ observe_state ψ (reply v) }}) ->
  adequate (Λ:=c_lang) NotStuck e σ (λ v τ, φ v τ ∧ next ψ (reply v) τ ∧ extends_heap base τ.(st_heap)).
Proof.
  intros Hbase Ha Hact Hwp.
  apply (borrowed_observations Σ e σ base kind ls vs start next φ ψ reply Hbase Ha Hact).
  intros G. iIntros "Hblocks Htable Hprev".
  iPoseProof (Hwp G with "Hblocks Htable") as "Hwp".
  iApply (wp_wand with "Hwp"). iIntros (v) "Hobs". by iFrame.
Qed.

Theorem framed_observations Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state)
    base kind ls vs start next φ :
  heap_state_invariant base ->
  alloc_new_blocks base kind ls vs start ->
  activation start (st_heap σ) next ->
  (∀ `{!refinedcG Σ}, native_blocks kind ls vs -∗ native_functions_at (st_fntbl σ) -∗
    WP e {{ observe_state φ }}) ->
  adequate (Λ:=c_lang) NotStuck e σ (λ v τ, φ v τ ∧ next φ v τ ∧ extends_heap base τ.(st_heap)).
Proof.
  intros Hbase Ha Hact Hwp.
  apply (independent_observations Σ e σ base kind ls vs start next φ φ (λ v, v) Hbase Ha Hact).
  intros G. iIntros "Hblocks Htable".
  iPoseProof (Hwp G with "Hblocks Htable") as "Hwp".
  iApply (wp_wand with "Hwp"). iIntros (v) "Hobs". by iSplit.
Qed.

Theorem activation_observations Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state)
    base kind ls vs start next φ :
  heap_state_invariant base ->
  alloc_new_blocks base kind ls vs start ->
  activation start (st_heap σ) next ->
  (∀ `{!refinedcG Σ}, native_blocks kind ls vs -∗ native_functions_at (st_fntbl σ) -∗
    WP e {{ observe_state φ }}) ->
  adequate (Λ:=c_lang) NotStuck e σ (λ v τ, φ v τ ∧ next φ v τ).
Proof.
  intros Hbase Ha Hact Hwp.
  destruct (framed_observations Σ e σ base kind ls vs start next φ Hbase Ha Hact Hwp)
    as [Hpost Hsafe]. constructor; last done.
  intros rest τ v Hsteps. destruct (Hpost rest τ v Hsteps) as [Hφ [Hnext _]]. done.
Qed.

Theorem activation_adequacy Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state)
    base kind ls vs start next φ :
  heap_state_invariant base ->
  alloc_new_blocks base kind ls vs start ->
  activation start (st_heap σ) next ->
  (∀ `{!refinedcG Σ}, native_blocks kind ls vs -∗ native_functions_at (st_fntbl σ) -∗
    WP e {{ observe_state φ }}) ->
  adequate (Λ:=c_lang) NotStuck e σ (next φ).
Proof.
  intros Hbase Ha Hact Hwp.
  destruct (activation_observations Σ e σ base kind ls vs start next φ Hbase Ha Hact Hwp)
    as [Hpost Hsafe]. constructor; last done.
  intros rest τ v Hsteps. exact (proj2 (Hpost rest τ v Hsteps)).
Qed.
