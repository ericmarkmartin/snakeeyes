From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Lookup HookOverride Interop NativeExamples
  CallStack CallExecution.
From SnakeEyes.Palladium Require Import StackRuns StackCallbacks.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeSpace.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution MixedCallbacks.

Local Open Scope nat_scope.

(* The two programs have different native instructions and different
   worlds. Relate observations of completed top-level executions.
   No particular reduction count or deterministic lookup is assumed. *)
Section Preservation.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable model : lookup_model hook_world nat unit.
  Local Notation p := (mixed_program ptr syms model).
  Local Notation abstract := (callback_program model).
  Local Notation frame k x := (frame_change (method_body syms k) NULL_loc (address_of ptr x)).

  Theorem echo_correspondence w prev σ x out u next τ :
    linked syms σ ->
    stack_terminates p (Dispatching 13 [15;x] []) (((w,prev),σ),None)
      out ((u,next),τ) <->
    stack_terminates abstract (Dispatching 13 [15;x] []) (w,None) out u ∧
      next = x :: prev ∧ frame Echo x σ τ.
  Proof.
    intros H. rewrite (mixed_echo ptr syms model w prev σ x out u next τ H)
      call_termination (stack_echo_call model x w out u). tauto.
  Qed.

  Theorem relay_correspondence prev σ out u next τ :
    linked syms σ ->
    stack_terminates p (Dispatching 13 [10;11] []) (((hook_start,prev),σ),None)
      out ((u,next),τ) <->
    stack_terminates abstract (Dispatching 13 [10;11] []) (hook_start,None) out u ∧
      next = prev ∧ frame Relay 11 σ τ.
  Proof.
    intros H. by rewrite (mixed_relay ptr syms model prev σ out u next τ H)
      call_termination (stack_relay_call model out u).
  Qed.

  Definition restored σ τ :=
    τ.(st_heap).(hs_heap) = σ.(st_heap).(hs_heap) ∧ τ.(st_fntbl) = σ.(st_fntbl) ∧
    heap_state_invariant τ.(st_heap) ∧ linked syms τ.

  Lemma frame_restored k x σ τ :
    linked syms σ -> heap_state_invariant σ.(st_heap) ->
    frame k x σ τ -> restored σ τ.
  Proof.
    intros Hlink Hσ H.
    have Hlayout : pair_layout (method_body syms k) by destruct k.
    destruct (frame_restores _ _ _ _ _ Hlayout H) as [Hheap Hft].
    split; first done. split; first done. split.
    - destruct H as (a & b & hs & Hslots & Hrelease). by eapply private_pair_valid.
    - unfold linked. by rewrite Hft.
  Qed.

  Theorem realize_echo w prev σ x out u :
    linked syms σ -> heap_state_invariant σ.(st_heap) -> room_for_pair σ ->
    stack_terminates abstract (Dispatching 13 [15;x] []) (w,None) out u <->
    ∃ τ, stack_terminates p (Dispatching 13 [15;x] []) (((w,prev),σ),None)
      out ((u,x::prev),τ) ∧ restored σ τ.
  Proof.
    intros Hlink Hv Hroom. split.
    - intros Ha. destruct (private_pair (method_body syms Echo) NULL_loc (address_of ptr x)
        σ eq_refl Hroom) as (a & b & hs & τ & Hslots & Hrelease).
      have Hframe : frame Echo x σ τ by exists a,b,hs.
      exists τ. split.
      + by apply echo_correspondence.
      + by eapply frame_restored.
    - intros (τ & Hexec & _). by apply echo_correspondence in Hexec as [H _].
  Qed.

  Theorem realize_relay prev σ out u :
    linked syms σ -> heap_state_invariant σ.(st_heap) -> room_for_pair σ ->
    stack_terminates abstract (Dispatching 13 [10;11] []) (hook_start,None) out u <->
    ∃ τ, stack_terminates p (Dispatching 13 [10;11] []) (((hook_start,prev),σ),None)
      out ((u,prev),τ) ∧ restored σ τ.
  Proof.
    intros Hlink Hv Hroom. split.
    - intros Ha. destruct (private_pair (method_body syms Relay) NULL_loc (address_of ptr 11)
        σ eq_refl Hroom) as (a & b & hs & τ & Hslots & Hrelease).
      have Hframe : frame Relay 11 σ τ by exists a,b,hs.
      exists τ. split.
      + by apply relay_correspondence.
      + by eapply frame_restored.
    - intros (τ & Hexec & _). by apply relay_correspondence in Hexec as [H _].
  Qed.
End Preservation.
