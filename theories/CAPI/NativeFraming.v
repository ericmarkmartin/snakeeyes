From iris.program_logic Require Import adequacy.
From iris.algebra Require Import auth gmap.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeAdequacy NativeTable.

(* A proof that only needs function entries can run with the whole
   original heap framed. It may still allocate and retire local
   storage, so the final allocation map can grow. *)
Definition extends_heap (h t : heap_state) :=
  h.(hs_heap) ⊆ t.(hs_heap) ∧ h.(hs_allocs) ⊆ t.(hs_allocs) ∧ heap_state_invariant t.

Section Saved.
  Context `{!heapG Σ}.

  Definition frozen_cells h :=
    (own heap_heap_name (◯ to_heapUR h.(hs_heap)) ∗
     ([∗ map] i ↦ a ∈ to_alloc_meta_map h.(hs_allocs), i ↪[heap_alloc_meta_map_name]□ a) ∗
     ([∗ map] i ↦ b ∈ to_alloc_alive_map h.(hs_allocs), i ↪[heap_alloc_alive_map_name] b))%I.

  Lemma previous_cells h t :
    heap_ctx t -∗ own heap_heap_name (◯ to_heapUR h) -∗ ⌜h ⊆ t⌝.
  Proof.
    iIntros "Ht Hh". rewrite map_subseteq_spec. iIntros (a [i lk b] Ha).
    iApply (heap_mapsto_mbyte_lookup_1 lk (NULL_loc.1,a) i t b with "Ht [Hh]").
    iApply (own_mono with "Hh"). apply auth_frag_mono.
    apply singleton_included_l. exists (to_heap_cellR (HeapCell i lk b)).
    split; last done. by rewrite /to_heapUR lookup_fmap Ha.
  Qed.

  Lemma observe_frozen h t :
    heap_state_ctx t -∗ frozen_cells h -∗ ⌜extends_heap h t⌝.
  Proof.
    iIntros "(%Hinv & Ht & Hm & Ha) (Hprev & Hmeta & Halive)".
    iDestruct (previous_cells with "Ht Hprev") as %Hbytes.
    iDestruct (ghost_map_lookup_big _ with "Hm Hmeta") as %Hmeta.
    iDestruct (ghost_map_lookup_big _ with "Ha Halive") as %Halive.
    iPureIntro. split; first done. split; last done.
    rewrite map_subseteq_spec in Hmeta. rewrite map_subseteq_spec in Halive.
    rewrite map_subseteq_spec.
    intros i al Hi.
    specialize (Hmeta i (to_alloc_metaR al) ltac:(by rewrite /to_alloc_meta_map lookup_fmap Hi)).
    specialize (Halive i (al_alive al) ltac:(by rewrite /to_alloc_alive_map lookup_fmap Hi)).
    rewrite /to_alloc_meta_map lookup_fmap in Hmeta.
    rewrite /to_alloc_alive_map lookup_fmap in Halive.
    destruct (hs_allocs t !! i) as [[a n alive k]|] eqn:Hlookup;
      rewrite Hlookup in Hmeta,Halive |- *; last discriminate.
    destruct al. cbn in Hmeta,Halive. by simplify_eq.
  Qed.
End Saved.

Lemma initialize_frozen Σ `{!nativePreG Σ} σ :
  heap_state_invariant σ.(st_heap) ->
  ⊢ |==> ∃ H : heapG Σ, @state_ctx Σ H σ ∗ @frozen_cells Σ H σ.(st_heap) ∗
    @native_functions_at Σ H σ.(st_fntbl).
Proof.
  iIntros (Hvalid).
  iMod (own_alloc (● to_heapUR σ.(st_heap).(hs_heap) ⋅ ◯ to_heapUR σ.(st_heap).(hs_heap)))
    as (γh) "[Hh Hbytes]".
  { apply auth_both_valid_discrete. split; [done|apply to_heapUR_valid]. }
  iMod (ghost_map_alloc (to_alloc_meta_map σ.(st_heap).(hs_allocs))) as (γm) "[Hm Hmeta]".
  iAssert (|==> [∗ map] i ↦ a ∈ to_alloc_meta_map σ.(st_heap).(hs_allocs),
    i ↪[γm]□ a)%I with "[Hmeta]" as ">Hmeta".
  { iApply big_sepM_bupd. iApply (big_sepM_impl with "Hmeta"). iIntros "!>" (i a _) "Ha".
    by iApply ghost_map_elem_persist. }
  iMod (ghost_map_alloc (to_alloc_alive_map σ.(st_heap).(hs_allocs))) as (γa) "[Ha Halive]".
  iMod (ghost_map_alloc (st_fntbl σ)) as (γf) "[Hf Hentries]".
  set H := HeapG Σ _ γh _ γm _ γa _ γf.
  iExists H. rewrite /state_ctx /heap_state_ctx /heap_ctx /fntbl_ctx
    /alloc_meta_ctx /alloc_alive_ctx /frozen_cells. iFrame.
  iSplitR; first done. iApply big_sepM_bupd. iApply (big_sepM_impl with "Hentries").
  iIntros "!>" (a f Hlookup) "H". rewrite fntbl_entry_eq.
  iExists a. iSplitR; first done. by iApply ghost_map_elem_persist.
Qed.

Theorem borrowed_adequacy Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state) (φ : val -> Prop) :
  heap_state_invariant σ.(st_heap) ->
  (∀ `{!refinedcG Σ}, native_functions_at (st_fntbl σ) -∗ frozen_cells σ.(st_heap) -∗
    WP e {{ v, ⌜φ v⌝ ∗ frozen_cells σ.(st_heap) }}) ->
  adequate (Λ:=c_lang) NotStuck e σ (λ v τ,
    τ.(st_fntbl) = σ.(st_fntbl) ∧ φ v ∧ extends_heap σ.(st_heap) τ.(st_heap)).
Proof.
  intros Hvalid Hwp. apply adequate_table.
  eapply (native_adequacy_with Σ e σ (λ H, (@frozen_cells Σ H σ.(st_heap) ∗
    @native_functions_at Σ H σ.(st_fntbl))%I)).
  - by apply initialize_frozen.
  - intros G. iIntros "[Hprev Hentries]". iPoseProof (Hwp G with "Hentries Hprev") as "Hwp".
    iApply (wp_wand with "Hwp").
    iIntros (v) "[%Hv Hprev]". iIntros (τ) "[Hheap _]".
    iDestruct (observe_frozen with "Hheap Hprev") as %Hmore. done.
Qed.

Theorem framed_adequacy Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state) (φ : val -> Prop) :
  heap_state_invariant σ.(st_heap) ->
  (∀ `{!refinedcG Σ}, native_functions_at (st_fntbl σ) -∗ WP e {{ v, ⌜φ v⌝ }}) ->
  adequate (Λ:=c_lang) NotStuck e σ (λ v τ,
    τ.(st_fntbl) = σ.(st_fntbl) ∧ φ v ∧ extends_heap σ.(st_heap) τ.(st_heap)).
Proof.
  intros Hvalid Hwp. apply (borrowed_adequacy Σ); first done.
  intros G. iIntros "Hentries $". by iApply Hwp.
Qed.
