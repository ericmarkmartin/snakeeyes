From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride
  Interop NativeExamples CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionEffects FrameControl StackCallbacks StackRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReserve NativeLocals
  NativeInitialize NativeActivation NativeUnchanged NativeReclaim NativeAvailability NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices VectorProbeInstance VectorProbePath
  DispatchStorage DispatchSpace DispatchLookup DispatchLink DispatchRelayRun DispatchRelayWP
  MaskCall ProbeRelay ProbeReplay ProbeProgram ProbeInstallation ReplyService.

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
  Local Notation python := (frame_participant (callback_interface model) callback_bodies).
  Local Notation result := (exit_value probe_pointers out).

  (* Reserve outer frames first and replay the byte-level lookup
     under all of them. On the fallback route the count mask runs
     before reentry. The reader preserves the native state, including
     every suspended frame, even when attribute lookup raises. *)
  Theorem installed_probe_completes start :
    reader_installation s out start -> reader_space s start ->
    effect_at (get model Attribute 2 6) hook_start answer final ->
    ∃ τ, stack_terminates (probe_program s model) (Dispatching 13 [10;11] [])
      ((world,start),None) out ((final,log),τ) ∧
      τ.(st_fntbl) = start.(st_fntbl) ∧ keeps_base start.(st_heap) result τ.
  Proof.
    intros [Himg Hcode Hlinks Hcheck] Hspace Hget.
    have Hvalid := proj2 (proj2 Himg).
    destruct (Hlinks world) as (Hfn & Hwrap & Hthread & Hdispatch).
    destruct (reserve_arguments _ _ (method_body symbols_here Relay) NULL_loc probe_object
      _ (5 + reader_pairs start) eq_refl Hspace) as (a & b & hs & Hpair & Hmore).
    destruct (reserve_local _ _ _ (4 + reader_pairs start) (dispatch_thread c) probe_object Hmore)
      as (d & l & ht & Hlocal & Havailable).
    pose (inner := entry_state start (initialized (public_sites c) ht l)).
    have Houter := wrapper_activation symbols_here c _ _ _ _ _ _ _ _ Hpair
      (local_written _ _ _ _ (dispatch_thread c) _ Hlocal).
    have Hg := activated_extends _ _ _ Hvalid Houter.
    have Hlink := enter_call_link _ _ _ _ _ _ _ Hdispatch Hg.
    have Hv : heap_state_invariant inner.(st_heap) := proj2 (proj2 Hg).
    destruct (reserve_dispatch_stages _ _ c probe_object target inner (reader_pairs start) Havailable)
      as (cells & h & Hl & Hframe & Hstart & Hsaved & Hfull).
    have Hmasklink := proj1 (proj2 (proj2 Hlink)).
    destruct (replay_probe_with s inner cells h (Nat.pred (checker_space c start))
      Hcode Hmasklink Hstart Hsaved)
      as (loaded & current & Hlookup & Hmask & Hbytes).
    have Hload := lookup_completion c inner probe_object target h loaded
      (proj1 (proj2 Hlink)) Hlookup (frame_extends _ _ _ _ _ _ Hv Hframe).
    have [_ Hact] := masked_after_lookup c inner probe_object cells target h loaded current
      Hload (proj1 (proj2 (proj2 Hlink))) Hmask Hv Hl Hframe.
    pose (mid := entry_state inner (callback_heap cells target current)).
    have Hstack := compose_activation _ _ _ _ _ Houter Hact.
    have Hresume := activation_keeps_base _ _ mid result Hvalid Hstack.
    have Htest := test_grows _ _ _ _ _ (activated_extends _ _ _ Hvalid Hstack) Hcheck.
    have Hroom : capacity mid (checker_space c mid).
    { change (capacity mid (checker_space c start)).
      apply (capacity_down _ _ (reader_pairs start)); first (unfold reader_pairs; lia).
      apply (probe_capacity inner cells h target current _ Hbytes).
      destruct Hfull as (_ & x & _ & _ & _ & Hfree). by exists x. }
    have Hready : relay_ready symbols_here c start
        (call_link probe_pointers c (probe_pick s) inner world 11).
    { split; first done. split; first done. by split. }
    destruct (run_dispatched_relay_with_lookup choose_entry python probe_pointers symbols_here
      c (probe_pick s) probe_reject 10 11 world start a b hs d l ht cells h loaded current
      out (final,log) mid (keeps_base start.(st_heap)) result eq_refl Hready Hpair Hlocal
      Hv Hl Hframe Hlookup Hmask (probe_reader s model log mid _ _ Hget) eq_refl
      Htest Hroom Hresume) as (τ & Hrun & Hback & Hbase).
    exists τ. split; last by split; first exact (return_table _ _ Hback).
    by rewrite call_termination probe_caller.
  Qed.
  Local Notation start := (probe_start s).
  Theorem probe_completes :
    effect_at (get model Attribute 2 6) hook_start answer final ->
    ∃ τ, stack_terminates (probe_program s model) (Dispatching 13 [10;11] [])
      ((world,start),None) out ((final,log),τ) ∧
      τ.(st_fntbl) = start.(st_fntbl) ∧ keeps_base (probe_heap s) result τ.
  Proof.
    exact (installed_probe_completes start (probe_installation s out) (probe_available s)).
  Qed.
End Execution.
