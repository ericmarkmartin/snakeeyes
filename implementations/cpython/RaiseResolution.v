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
Definition raise_by (call : runtime_expr) : chain_fallback :=
  λ _ _ w plan u, plan = (Raised 7,Some call) ∧ u = w.

Theorem write_ready start call :
  start.(st_heap) = full_heap ->
  (∀ σ, σ.(st_fntbl) = start.(st_fntbl) ->
    writes_pending call σ fault_base (dispatch_thread dispatch_sites) (handle 7)
      (val_of_loc NULL_loc)) ->
  rejection_rule handles dispatch_sites start 1 nested_tail (raise_by call).
Proof.
  intros Hheap Hwrite σ next log [Htable Hactive].
  rewrite Hheap in Hactive. exists (Some call),σ. split; first done.
  destruct (write_adequate call _ (handle 7) σ _ _ _ thread_prefix
    (val_of_loc NULL_loc) thread_suffix _ _ eq_refl eq_refl
    (proj1 (proj1 thread_clear)) (Hwrite _ Htable) fault_valid live_blocks Hactive)
    as [Hpost Hsafe].
  constructor; last done. intros threads τ v Hrun.
  destruct (Hpost _ _ _ Hrun) as (Hft & Hbytes & Harg & Hmore).
  have [Hclass Hpending] := raised_fields _ Hmore Hbytes.
  split; first done. split; last done. split; by right.
Qed.

Theorem write_reaches start future call last v :
  start.(st_heap) = full_heap ->
  advances call start
    (of_val v) last ->
  last.(st_heap).(hs_allocs) ⊆ future.(hs_allocs) ->
  rejection_path start future (raise_by call).
Proof.
  intros Hheap Hsteps Hle σ next log k _ Hroom.
  have Hvalid : heap_state_invariant start.(st_heap).
  { rewrite Hheap. exact (alloc_new_blocks_invariant _ _ _ _ _ live_blocks fault_valid). }
  destruct (replay_reserved _ _ _ _ _ _ _ Hvalid Hsteps Hle Hroom)
    as (τ & Hpath & Hcapacity).
  exists (Some call),σ,τ.
  split; first done. split; last done. by exists v.
Qed.

Definition raise_action (set : addr) : chain_fallback :=
  raise_by (setter_call set (dispatch_thread dispatch_sites) (handle 7)).

Theorem raise_ready start set xdec dec :
  start.(st_heap) = full_heap -> setter_link set xdec dec start ->
  rejection_rule handles dispatch_sites start 1 nested_tail (raise_action set).
Proof.
  intros Hheap Hlink. apply write_ready; first done. intros σ Htable.
  apply (setter_writes _ xdec dec); first apply val_to_of_loc.
  by rewrite /setter_link Htable.
Qed.

Theorem raise_reaches start future set last v :
  start.(st_heap) = full_heap ->
  advances (setter_call set (dispatch_thread dispatch_sites) (handle 7)) start
    (of_val v) last ->
  last.(st_heap).(hs_allocs) ⊆ future.(hs_allocs) ->
  rejection_path start future (raise_action set).
Proof. exact (write_reaches _ _ _ last v). Qed.
