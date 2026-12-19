From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeActivation NativeAdequacy NativeFraming
  NativeSegment NativeReplay NativeReserve NativeCompletion.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import EchoAdequacy NestedInstance VectorServices ReplyService
  PendingFields NestedStack DispatchHeap DispatchBinding DispatchInstance ThreadStorage
  ThreadRejection RaiseCompletion.

Local Open Scope nat_scope.

(* The resolution itself makes no change to the heap or logical
   state. Completion runs the linked setter before publishing 7. *)
Definition raise_action (set : addr) : chain_fallback :=
  λ _ _ w plan u, plan = (Raised 7,Some (setter_call set
    (dispatch_thread dispatch_sites) (handle 7))) ∧ u = w.

Theorem raise_ready start set xdec dec :
  start.(st_heap) = full_heap -> setter_link set xdec dec start ->
  rejection_rule handles dispatch_sites start 1 nested_tail (raise_action set).
Proof.
  intros Hheap Hlink σ next log [Htable Hactive].
  rewrite Hheap in Hactive.
  pose (act := setter_call set (dispatch_thread dispatch_sites) (handle 7)).
  exists (Some act),σ. split; first done.
  have Hnow : setter_link set xdec dec σ by rewrite /setter_link Htable.
  destruct (setter_adequate set xdec dec _ (handle 7) σ _ _ _ thread_prefix
    (val_of_loc NULL_loc) thread_suffix _ _ eq_refl eq_refl (val_to_of_loc NULL_loc)
    (proj1 (proj1 thread_clear)) Hnow fault_valid live_blocks Hactive)
    as [Hpost Hsafe].
  constructor; last done. intros threads τ v Hrun.
  destruct (Hpost _ _ _ Hrun) as (Hft & Hbytes & Harg & Hmore).
  have [Hclass Hpending] := raised_fields _ Hmore Hbytes.
  split; first done. split; last done. split; by right.
Qed.

Theorem raise_reaches start future set last v :
  start.(st_heap) = full_heap ->
  advances (setter_call set (dispatch_thread dispatch_sites) (handle 7)) start
    (of_val v) last ->
  last.(st_heap).(hs_allocs) ⊆ future.(hs_allocs) ->
  rejection_path start future (raise_action set).
Proof.
  intros Hheap Hsteps Hle σ next log k _ Hroom.
  have Hvalid : heap_state_invariant start.(st_heap).
  { rewrite Hheap. exact (alloc_new_blocks_invariant _ _ _ _ _ live_blocks fault_valid). }
  destruct (replay_reserved _ _ _ _ _ _ _ Hvalid Hsteps Hle Hroom)
    as (τ & Hpath & Hcapacity).
  exists (Some (setter_call set (dispatch_thread dispatch_sites) (handle 7))),σ,τ.
  split; first done. split; last done. by exists v.
Qed.
