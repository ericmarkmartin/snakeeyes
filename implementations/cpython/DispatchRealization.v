From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram
  StackRuns NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeInitialize
  NativeFallback NativeClosed NativeSegment NativeExtension NativeAdequacy NativeActivation
  NativeUnchanged NativeReserve NativeCapacity NativeAvailability NativeValidity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection.
From SnakeEyes.CPython Require Import EchoAdequacy NoArgsSteps VectorServices DispatchStorage
  DispatchReserve DispatchLink DispatchRelayWP DispatchRelayRun DispatchSpace DispatchBinding
  NestedRuns MaskService MaskCall ReplyService ReplyCall.

Local Open Scope nat_scope.

(* The mask runs before a nested callback. The result checker
   runs afterwards. No two such helpers overlap in this stack. *)
Definition helper_space c σ := Nat.max (mask_space c σ) (checker_space c σ).

Section Realization.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : vector_sites.
  Variable pick : slot_policy.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Hypothesis link : dispatch_installation ptr syms c pick start n tail.
  Variable log : list nat.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation p := (dispatched_program depth fails ptr syms c pick).
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation fail := (reject_call (W:=unit) 7).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Local Notation code := (method_body syms Relay).
  Local Notation result := (nested_result fails).
  Local Notation w := (tt,log).
  Local Notation object := (address_of ptr 11).

  Variable target : state.
  Local Notation pad := (helper_space c start).
  Local Notation enough := (λ σ k, reserve start target.(st_heap) σ (pad + k)).
  Local Notation echo := (invoke_c (echo_at syms) (pair_values NULL_loc object)).
  Hypothesis leaf :
    fails = false -> advances echo start (of_val (val_of_loc object)) target.

  Definition leaf_post : observation_rule :=
    if fails then (λ _, bytes_at object (ref_data n tail)) else counted_result object n tail.

  Definition resumes (next : return_rule) τ :=
    τ.(st_fntbl) = start.(st_fntbl) ∧ test_ready ptr c result τ ∧
    capacity τ (checker_space c τ) ∧ next leaf_post (exit_value ptr result) τ.

  Definition realizes := run_below depth fails ptr syms imports log (awaiting start) enough resumes.

  Lemma reached_echo : fails = false -> realizes 15 [11] 0.
  Proof.
    intros H σ next Hsaved (extra & a & -> & Hsep & Hbelow & Hspace).
    have Hpath := replay_path _ _ _ _ _ (leaf H) Hsep.
    have Hsafe := dispatched_echo _ _ _ _ _ _ _ _ _ link Hsaved.
    have Hpost := native_path_result _ _ _ _ _ Hsafe Hpath.
    exists (with_caller target extra). split.
    - have Heq : result = Returned 11 by rewrite /nested_result H.
      rewrite Heq. exact (path_run choose python ptr (method_entry ptr syms)
        imports fallback echo (with_caller start extra)
        w (Returned 11) (with_caller target extra) Hpath).
    - destruct Hpost as (Hft & _ & Hresume & Htest).
      split; first exact Hft.
      rewrite /leaf_post /nested_result H. split; first done. split; last done.
      have Hvalid := awaiting_valid _ _ _ _ _ _ _ _ _ link (awaiting_empty start).
      have Hbase := dispatched_echo _ _ _ _ _ _ _ _ _ link (awaiting_empty start).
      have Htarget := proj1 (native_path_result _ _ _ _ _ (adequate_valid _ _ _ Hvalid Hbase)
        (completed_path _ _ _ _ (leaf H))).
      have Hcapacity := capacity_after_leaf _ _ _ _ _ Htarget Hbelow Hspace.
      unfold checker_space. rewrite Hft. cbn [with_caller st_fntbl].
      eapply capacity_down; last exact Hcapacity. unfold helper_space, checker_space. lia.
  Qed.

  Lemma reached_error : fails = true -> realizes 8 [] 0.
  Proof.
    intros H σ next Hsaved (extra & a & _ & _ & _ & Hspace). exists σ. split.
    - rewrite (call_selected (stack_semantics p) 8 [] (w,σ) OtherEntry eq_refl)
        (unavailable_run choose python ptr (method_entry ptr syms) imports fallback).
      by rewrite /nested_result H.
    - split; first exact (proj1 Hsaved). rewrite /leaf_post H.
      split; first exact (missing_ready _ _ _ _ _ _ _ _ _ link Hsaved). split.
      { unfold checker_space. rewrite (proj1 Hsaved).
        eapply (capacity_down _ _ (pad+0)); last by exists a. unfold helper_space, checker_space. lia. }
      destruct link as [_ _ (base & kind & Hbase & Ha) _ _ _ _].
      exact (activation_unchanged _ _ _ _ _ _ _ _ Hbase Ha (proj2 Hsaved)).
  Qed.

  Lemma reached_relay x k : realizes x [] k -> realizes 10 [x] (6+k).
  Proof.
    intros Hinner σ next Hsaved Hspace.
    pose (arg := address_of ptr x).
    have Hvalid := awaiting_valid _ _ _ _ _ _ _ _ _ link Hsaved.
    have Hcode : full_link syms c pick σ.
    { unfold full_link, dispatch_link, mask_link, reply_link. rewrite (proj1 Hsaved).
      exact (relay_installation _ _ _ _ _ _ _ link). }
    have Hfit : reserve start target.(st_heap) σ (6+(pad+k)).
    { replace (6+(pad+k)) with (pad+(6+k)) by lia. exact Hspace. }
    destruct (reserve_arguments _ _ code NULL_loc arg _ (5+(pad+k)) eq_refl Hfit)
      as (a & b & hs & Hpair & Hmore).
    destruct (reserve_local _ _ _ (4+(pad+k)) (dispatch_thread c) arg Hmore)
      as (d & l & ht & Hlocals & Havailable).
    have Hwritten := local_written _ _ _ _ (dispatch_thread c) _ Hlocals.
    have Houter := wrapper_activation syms c σ a b hs d l arg _ Hpair Hwritten.
    have Hv := activated_valid _ _ _ Hvalid Houter.
    pose (inner := entry_state σ (initialized (public_sites c) ht l)).
    destruct (reserve_dispatch _ _ c arg (pick w x) inner (pad+k) Havailable)
      as (cells & h & Hl & Hframe & Hroom).
    have Hmask : mask_link c inner.
    { by destruct Hcode as (_ & _ & _ & _ & _ & Hmask & _). }
    have Hpad : mask_space c inner ≤ pad.
    { unfold mask_space, inner. cbn [entry_state st_fntbl]. rewrite (proj1 Hsaved).
      apply Nat.le_max_l. }
    have Hcount : pad+k = mask_space c inner + (pad - mask_space c inner + k) by lia.
    rewrite Hcount in Hroom.
    destruct (prepare_mask _ _ c inner cells (pick w x) h _ Hmask Hroom)
      as (current & Hreceipt & Hremaining).
    rewrite -Hcount in Hremaining.
    have [_ Hactivate] := masked_frame c inner arg cells (pick w x) h current
      Hmask Hreceipt Hv Hl Hframe.
    have Hfull : awaiting start (entry_state inner (callback_heap cells (pick w x) current))
      (λ φ, dispatch_reply c arg cells (pick w x) (outer_returns syms c a b d l (next φ))).
    { split; first exact (proj1 Hsaved).
      exact (compose_activation _ _ _ _ _ (proj2 Hsaved)
        (compose_activation _ _ _ _ _ Houter Hactivate)). }
    destruct (Hinner _ _ Hfull Hremaining) as (mid & Hrun & Hmid & Htest & Hcapacity & Hreturn).
    destruct (run_dispatched_relay choose python ptr syms c pick fallback
      10 x w σ a b hs d l ht cells h current result w mid (next leaf_post) (exit_value ptr result)
      eq_refl Hcode Hpair Hlocals Hv Hl Hframe Hreceipt Hrun (eq_trans Hmid (eq_sym (proj1 Hsaved)))
      Htest Hcapacity Hreturn) as (τ & Hcall & Hτ & Hpost).
    exists τ. split; first done. have Hft := return_table _ _ Hτ.
    split; first congruence. split; first exact (test_after _ _ _ _ _ Hτ Htest).
    split; last done. unfold checker_space. rewrite Hft. by eapply return_capacity.
  Qed.

  (* Pairs of eight-byte slots pay for the two relay arguments, the
     wrapper's two slots, and the dispatcher's eight slots. *)
  Theorem reaches_dispatch :
    enough start (call_space 6 depth fails) ->
    ∃ τ, stack_terminates p (Dispatching 13 [10;thunk_id depth] []) ((w,start),None)
      result (w,τ) ∧ τ.(st_fntbl) = start.(st_fntbl) ∧ leaf_post (exit_value ptr result) τ.
  Proof.
    intros Hspace.
    have Hrun := run_chain depth fails ptr syms imports log (awaiting start) enough resumes
      6 reached_relay reached_echo reached_error.
    destruct (Hrun start _ (awaiting_empty start) Hspace) as (τ & Hcall & Hft & _ & _ & Hpost).
    exists τ. split; last done. by apply call_termination.
  Qed.
End Realization.
