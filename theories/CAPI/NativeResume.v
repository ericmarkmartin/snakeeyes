From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativePair NativeReturn NativeSpace NativeHistory.

(* A suspended frame is still releasable after a nested execution
   that preserves its bytes and allocation records. Other records,
   in particular dead slots of the nested invocation, stay in place. *)
Lemma transport_free_block h l ly ht kind h' :
  free_block h kind l ly ht ->
  h'.(hs_heap) = h.(hs_heap) -> keeps h.(hs_allocs) h'.(hs_allocs) ->
  ∃ ht', free_block h' kind l ly ht' ∧
    ht'.(hs_heap) = ht.(hs_heap) ∧ keeps ht.(hs_allocs) ht'.(hs_allocs).
Proof.
  intros Hfree Hheap Hkeep.
  inversion Hfree as [? ? i ? ? v live dead Hloc Hentry Hlen Hbytes]; subst.
  eexists. split.
  - apply (FreeBlock h' l i ly kind v); [done|by apply Hkeep|done|by rewrite Hheap].
  - cbn [hs_heap hs_allocs]. split; first by rewrite Hheap. by apply keeps_insert.
Qed.

Lemma transport_free h ls ht kind h' :
  free_blocks h kind ls ht ->
  h'.(hs_heap) = h.(hs_heap) -> keeps h.(hs_allocs) h'.(hs_allocs) ->
  ∃ ht', free_blocks h' kind ls ht' ∧
    ht'.(hs_heap) = ht.(hs_heap) ∧ keeps ht.(hs_allocs) ht'.(hs_allocs).
Proof.
  intros H. revert h'. induction H as [h k|h m ht l ly k ls Hf Hr IH]; intros h' Hheap Hkeep.
  - exists h'. split; [constructor|done].
  - destruct (transport_free_block _ _ _ _ _ _ Hf Hheap Hkeep) as (m' & Hstep & Hm & Hk).
    destruct (IH _ Hm Hk) as (ht' & Hrest & Hfinal). exists ht'.
    split; last done. by econstructor.
Qed.

Lemma resume_pair fn self obj σ a b hs mid :
  pair_layout fn ->
  pair_storage fn self obj σ a b hs ->
  preserved (entry_state σ hs) mid ->
  ∃ τ, released (pair_frame fn a b) mid τ ∧ preserved σ τ.
Proof.
  intros Hlayout Hslots (Htable & Hheap & Hkeep & Hvalid).
  destruct (release_pair _ _ _ _ _ _ _ Hlayout Hslots) as (τ & Hfree & Hrestored).
  destruct (transport_free _ _ _ _ _ (proj1 Hfree) Hheap Hkeep)
    as (ht & Hrelease & Hbytes & Hall).
  exists (entry_state mid ht). split; first by split.
  split; first done. split; first by cbn [entry_state st_heap]; rewrite Hbytes.
  split.
  - intros i x Hlookup. apply Hall.
    by eapply pair_keeps; [exact Hlayout|exact Hslots|exact Hfree|].
  - intros Hσ. eapply free_blocks_invariant; first exact Hrelease.
    apply Hvalid. eapply alloc_new_blocks_invariant; [exact (proj2 Hslots)|done].
Qed.

Lemma returned_pair fn self obj σ a b hs mid τ :
  pair_layout fn ->
  pair_storage fn self obj σ a b hs ->
  preserved (entry_state σ hs) mid ->
  released (pair_frame fn a b) mid τ ->
  preserved σ τ.
Proof.
  intros Hlayout Hslots Hmid [Hfree Htable].
  destruct (resume_pair _ _ _ _ _ _ _ _ Hlayout Hslots Hmid)
    as (t & [Hf Ht] & Hret).
  have Heq := free_blocks_inj _ _ _ _ _ Hfree Hf.
  have -> : τ = t by destruct τ,t; cbn in Heq,Htable,Ht; f_equal; congruence.
  done.
Qed.
