From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride
  Interop NativeExamples CallStack Participants CallExecution ExceptionDelivery.
From SnakeEyes.Palladium Require Import ExpressionEffects FrameControl StackCallbacks StackRuns DeliveredRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReserve NativeLocals
  NativeInitialize NativeActivation NativeUnchanged NativeReclaim NativeAvailability NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices VectorProbeInstance VectorProbePath
  DispatchStorage DispatchSpace DispatchLookup DispatchLink DispatchRelayRun DispatchRelayWP
  MaskCall ProbeRelay ProbeReplay ProbeProgram ProbeInstallation ReplyService DeliveryHeap DeliveryTable
  DeliveryProgram DeliveryWitness DeliverySpace DeliveryReplay.

Local Open Scope nat_scope.

Section Execution.
  Variable s : probe_case.
  Variable model : lookup_model hook_world nat unit.
  Variable log : list nat.
  Variable answer : api_result nat unit.
  Variable final : hook_world.
  Local Notation world := (hook_start,log).
  Local Notation out := (name_exception (λ _ : unit,7) answer).
  Local Notation c := probe_sites.
  Local Notation target := (probe_target s).
  Local Notation python := (delivery_frames model).
  Local Notation start := (delivery_table s).
  Local Notation result := (exit_value probe_pointers out).

  (* There are three points where a finite native trace uses fresh
     storage. The lookup executes first, the optional argument mask
     follows, then the setter may run while all caller frames remain
     suspended. The checker gets the same three free pairs on exit. *)
  Theorem physical_reader_completes :
    reader_case out ->
    effect_at (get model Attribute 2 6) hook_start answer final ->
    ∃ τ, stack_terminates (delivery_program s model) (Dispatching 13 [10;11] [])
      ((world,start),None) out ((final,log),τ) ∧
      τ.(st_fntbl) = start.(st_fntbl) ∧ keeps_base (reply_image s out) result τ.
  Proof.
    intros Hcase Hget. have Hvalid := delivery_valid s. have Hspace := delivery_room s.
    destruct (delivery_dispatch s world) as (Hfn & Hwrap & Hthread & Hdispatch).
    destruct (reserve_arguments _ _ (method_body symbols_here Relay) NULL_loc probe_object
      _ 8 eq_refl Hspace) as (a & b & hs & Hpair & Hmore).
    destruct (reserve_local _ _ _ 7 (dispatch_thread c) probe_object Hmore)
      as (d & l & ht & Hlocal & Havailable).
    pose (inner := entry_state start (initialized (public_sites c) ht l)).
    have Houter := wrapper_activation symbols_here c _ _ _ _ _ _ _ _ Hpair
      (local_written _ _ _ _ (dispatch_thread c) _ Hlocal).
    have Hg := activated_extends _ _ _ Hvalid Houter.
    have Hlink := enter_call_link _ _ _ _ _ _ _ Hdispatch Hg.
    have Hv : heap_state_invariant inner.(st_heap) := proj2 (proj2 Hg).
    destruct (reserve_dispatch_stages _ _ c probe_object target inner 3 Havailable)
      as (cells & h & Hl & Hframe & Hstart & Hsaved & Hfull).
    have Hmasklink := proj1 (proj2 (proj2 Hlink)).
    destruct (replay_probe_reserving s inner cells h (delivery_future s) 2
      (delivery_lookup s) Hmasklink (history_retained s) Hstart Hsaved)
      as (loaded & current & Hlookup & Hmask & Hbytes & Hfresh).
    have Hload := lookup_completion c inner probe_object target h loaded
      (proj1 (proj2 Hlink)) Hlookup (frame_extends _ _ _ _ _ _ Hv Hframe).
    have [_ Hact] := masked_after_lookup c inner probe_object cells target h loaded current
      Hload (proj1 (proj2 (proj2 Hlink))) Hmask Hv Hl Hframe.
    pose (mid := entry_state inner (callback_heap cells target current)).
    have Hstack := compose_activation _ _ _ _ _ Houter Hact.
    have Hreserve := reserve_notice s inner cells h target current 3 eq_refl Hfull Hbytes
      (notice_fresh_after_probe s current Hfresh) (activated_extends _ _ _ Hvalid Hstack).
    destruct (reach_reply s out (final,log) mid Hcase Hreserve) as (replied & Hexit & Harea).
    have Hreply := reply_result s (final,log) out mid.(st_heap) _ ((final,log),replied)
      Hcase Hstack Hexit.
    destruct Hreply as (_ & Htable & Hgrows & Hresume).
    have Hft : replied.(st_fntbl) = start.(st_fntbl) := Htable.
    have Htest := reply_check s out replied Hcase Hgrows.
    have Hroom : capacity replied (checker_space c replied).
    { unfold checker_space. rewrite Hft. exact Harea. }
    have Hready : relay_ready symbols_here c start
        (call_link probe_pointers c (probe_pick s) inner world 11).
    { split; first done. split; first done. by split. }
    destruct (run_dispatched_relay_with_lookup choose_entry python probe_pointers symbols_here
      c (probe_pick s) probe_reject 10 11 world start a b hs d l ht cells h loaded current
      out (final,log) replied (keeps_base (reply_image s out)) result eq_refl Hready Hpair Hlocal
      Hv Hl Hframe Hlookup Hmask (delivery_reader s model log mid _ _ _ Hget Hexit) Hft
      Htest Hroom Hresume) as (τ & Hrun & Hback & Hbase).
    exists τ. split.
    - rewrite call_termination. exact (delivery_caller s model _ _ _ Hrun).
    - split; last exact Hbase. by rewrite (return_table _ _ Hback).
  Qed.
End Execution.
