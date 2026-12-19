From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeClosed NativeSegment NativeExtension
  NativeCapacity NativeReserve NativeAvailability.

Lemma path_valid e σ v τ :
  native_path e σ v τ ->
  heap_state_invariant σ.(st_heap) -> heap_state_invariant τ.(st_heap).
Proof.
  induction 1 as [|e σ q ρ v τ [K a b _ _ H] Hpath IH]; first done.
  intros Hvalid. apply IH. by eapply runtime_step_preserves_invariant.
Qed.

(* Two alternative paths may use overlapping address ranges if the
   caller reserves every allocation record that either path visits.
   The running path need only use a subset of those records. *)
Lemma replay_reserved e start v last future σ n :
  heap_state_invariant start.(st_heap) ->
  advances e start (of_val v) last ->
  last.(st_heap).(hs_allocs) ⊆ future.(hs_allocs) ->
  reserve start future σ n ->
  ∃ τ, native_path e σ v τ ∧ capacity τ n.
Proof.
  intros Hvalid Hsegment Hle (extra & a & -> & Hsep & Hbelow & Hroom).
  have Hlast := path_valid _ _ _ _ (completed_path _ _ _ _ Hsegment) Hvalid.
  exists (with_caller last extra). split.
  - apply replay_path; first done. intros i al Hi. apply Hsep. by eapply lookup_weaken.
  - refine (capacity_after_leaf _ _ _ _ _ Hlast _ Hroom).
    intros i al Hi. apply (Hbelow i). by eapply lookup_weaken.
Qed.
