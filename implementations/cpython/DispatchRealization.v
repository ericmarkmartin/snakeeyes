From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram
  StackRuns NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeInitialize
  NativeCompletion NativeClosed NativeSegment NativeExtension NativeAdequacy NativeActivation
  NativeUnchanged NativeReserve NativeCapacity NativeAvailability NativeReplay.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection.
From SnakeEyes.CPython Require Import EchoAdequacy NoArgsSteps VectorServices DispatchStorage
  DispatchReserve DispatchLink DispatchRelayWP DispatchRelayRun DispatchSpace DispatchBinding
  NestedStack NestedRuns MaskService MaskCall ReplyService ReplyCall.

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
  Variable reject : chain_fallback.
  Variable start : state.
  Variable n : Z.
  Variable tail : val.
  Hypothesis link : dispatch_installation ptr syms c pick start n tail.
  Hypothesis Hreject : rejection_rule ptr c start n tail reject.
  Variable log : list nat.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation p := (dispatch_with depth fails ptr syms c pick reject).
  Local Notation bodies := (nested_bodies depth fails).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation choose := (method_select (Aux:=list nat) (route_at depth)).
  Local Notation python := (frame_participant api bodies).
  Local Notation code := (method_body syms Relay).
  Local Notation result := (nested_result fails).
  Local Notation w := (tt,log).
  Local Notation object := (address_of ptr 11).

  Variable target : bool -> state.
  Hypothesis Hcomplete : rejection_path start (target true).(st_heap) reject.
  Local Notation pad := (helper_space c start).
  Local Notation enough := (λ σ k, reserve start (target fails).(st_heap) σ (pad + k)).
  Local Notation echo := (invoke_c (echo_at syms) (pair_values NULL_loc object)).
  Hypothesis leaf :
    fails = false -> advances echo start (of_val (val_of_loc object)) (target false).

  Definition leaf_post : observation_rule :=
    if fails then (λ _, bytes_at object (ref_data n tail)) else counted_result object n tail.

  Definition resumes (next : return_rule) τ :=
    τ.(st_fntbl) = start.(st_fntbl) ∧ test_ready ptr c result τ ∧
    capacity τ (checker_space c τ) ∧ next leaf_post (exit_value ptr result) τ.

  Definition realizes := run_below depth fails ptr syms imports reject log (awaiting start) enough resumes.

  Lemma reached_echo : fails = false -> realizes 15 [11] 0.
  Proof.
    intros H σ next Hsaved Hspace. rewrite H in Hspace.
    have Hvalid := awaiting_valid _ _ _ _ _ _ _ _ _ link (awaiting_empty start).
    destruct (replay_reserved _ _ _ _ _ _ _ Hvalid (leaf H) (reflexivity (target false).(st_heap).(hs_allocs)) Hspace)
      as (τ & Hpath & Hcapacity).
    have Hsafe := dispatched_echo _ _ _ _ _ _ _ _ _ link Hsaved.
    have Hpost := native_path_result _ _ _ _ _ Hsafe Hpath.
    exists τ. split.
    - have Heq : result = Returned 11 by rewrite /nested_result H.
      rewrite Heq. exact (path_run choose python ptr (method_entry ptr syms)
        imports reject echo σ w (Returned 11) τ Hpath).
    - destruct Hpost as (Hft & _ & Hresume & Htest).
      split; first exact (eq_trans Hft (proj1 Hsaved)).
      rewrite /leaf_post /nested_result H. split; first done. split; last done.
      unfold checker_space. rewrite Hft (proj1 Hsaved).
      eapply capacity_down; last exact Hcapacity. unfold helper_space, checker_space. lia.
  Qed.

  Lemma reached_error : fails = true -> realizes 8 [] 0.
  Proof.
    intros H σ next Hsaved Hspace. rewrite H in Hspace.
    destruct (Hcomplete σ next log _ Hsaved Hspace)
      as (code & ρ & τ & Haction & Hrun & Hroom).
    destruct (Hreject σ next log Hsaved) as (work & t & Hexit & Hsafe).
    destruct (proj1 (Hexit _ _) Haction) as [[= <-] [= <-]].
    destruct (completion_result _ _ _ _ Hsafe Hrun) as (Htable & Htest & Hafter).
    exists τ. split.
    - rewrite (call_selected (stack_semantics p) 8 [] (w,σ) OtherEntry eq_refl)
        (resolution_run choose python ptr (method_entry ptr syms) imports reject)
        /nested_result H.
      by exists code,ρ.
    - split; first by rewrite Htable (proj1 Hsaved).
      rewrite /leaf_post /nested_result H. split; first done. split; last done.
      unfold checker_space. rewrite Htable (proj1 Hsaved).
      eapply capacity_down; last exact Hroom. unfold helper_space, checker_space. lia.
  Qed.

  Lemma reached_relay x k : realizes x [] k -> realizes 10 [x] (6+k).
  Proof.
    intros Hinner σ next Hsaved Hspace.
    pose (arg := address_of ptr x).
    have Hvalid := awaiting_valid _ _ _ _ _ _ _ _ _ link Hsaved.
    have Hcode := awaiting_link _ _ _ _ _ _ _ _ _ link Hsaved.
    have Hfit : reserve start (target fails).(st_heap) σ (6+(pad+k)).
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
    destruct (run_dispatched_relay choose python ptr syms c pick reject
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
    have Hrun := run_chain depth fails ptr syms imports reject log (awaiting start) enough resumes
      6 reached_relay reached_echo reached_error.
    destruct (Hrun start _ (awaiting_empty start) Hspace) as (τ & Hcall & Hft & _ & _ & Hpost).
    exists τ. split; last done. by apply call_termination.
  Qed.
End Realization.
