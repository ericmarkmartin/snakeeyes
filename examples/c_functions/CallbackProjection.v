From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution NativeStack NativeStackRuns OpenExecution LocalNative LocalProjection.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionProduct
  FrameControl FrameExtension StackRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeHistory NativeResume
  NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution MixedWP.

(* Any Python registry and expression interface may use the two C
   methods. The additional state records effects private to the native
   binding, such as the history of explicit reference increments. *)
Section Programs.
  Context `{EqDecision Name} {W Id Frame Aux : Type}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable fallback : positional W Id Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation world := ((W * Aux) * state)%type.
  Definition erase (v : world) := v.1.1.
  Definition installed (v : world) := linked syms v.2.
  Definition stable (v t : world) := preserved v.2 t.2.
  Definition method_select f xs (v : world) := select_entry f xs (erase v).
  Definition extended_api := extend_expression state (extend_expression Aux api).
  Definition extended_fallback f xs := extend_effect (S:=Aux) (fallback f xs).
  Local Notation python := (frame_participant api bodies).
  Local Notation lifted := (frame_participant extended_api bodies).
  Local Notation native := (methods ptr syms retain extended_fallback).
  Definition abstract_methods := mixed select_entry python (callbacks fallback).
  Definition generated_methods := mixed method_select lifted native.
  Local Notation high := (stack_semantics abstract_methods).
  Local Notation low := (stack_semantics generated_methods).
  Local Notation P := (projected erase installed stable (call high)).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.

  Lemma stable_table v t : installed v -> stable v t -> installed t.
  Proof.
    intros H [Htable _]. unfold installed, linked. by rewrite Htable.
  Qed.

  Lemma project_frame key f xs v r t :
    local_entry lifted P key f xs v r t -> installed v ->
    enter high (PythonFrame key) f xs (erase v) r (erase t) ∧ stable v t.
  Proof.
    intros Hrun Hvalid.
    have Hstep : ∀ c v err op t, installed v -> move lifted c (v,err) op t ->
        move python c (erase v,err) op (erase t) ∧ stable v t.
    { intros c [[w i] σ] err op [[u j] τ] _ Hmove.
      apply frame_step_product in Hmove as [Hmove ->].
      apply frame_step_product in Hmove as [Hmove ->]. split; first done. apply preserved_refl. }
    destruct (project_local erase installed stable (call high) stable_table
      (λ a b c, preserved_trans a.2 b.2 c.2) lifted python ltac:(by intros)
      Hstep _ _ _ _ Hrun Hvalid) as [Hbody Hstable].
    split; last done. apply (local_body_sound select_entry python (callbacks fallback) (call high));
      first by auto. exact Hbody.
  Qed.

  Lemma project_method k f x v r t :
    local_entry native P (Some k) f [x] v r t -> installed v ->
    enter high (NativeEntry k) f [x] (erase v) r (erase t) ∧ stable v t.
  Proof.
    destruct v as [w σ], t as [u τ]. intros Hrun Hlink.
    apply entry_with_calls in Hrun. destruct k.
    - apply (execute_echo refer (answer P) ptr syms retain extended_fallback
        f x w σ r u τ Hlink) in Hrun as [-> [-> (a & b & hs & Hslots & Hfree)]].
      split.
      + apply (native_echo_run select_entry python fallback).
        unfold succeed, erase. cbn [fst]. by rewrite Hretain.
      + eapply returned_pair; [|exact Hslots|apply preserved_refl|exact Hfree]. done.
    - apply (execute_relay refer (answer P) ptr syms retain extended_fallback
        f x w σ r u τ Hlink) in Hrun as (a & b & hs & mid & Hslots & Hcall & Hfree).
      apply called in Hcall. destruct (Hcall Hlink) as [Hsub Hmid].
      split.
      + apply (native_relay_run select_entry python fallback). exact Hsub.
      + eapply returned_pair; [|exact Hslots|exact Hmid|exact Hfree]. done.
  Qed.

  Lemma project_missing f xs v r t :
    local_entry native P None f xs v r t -> installed v ->
    enter high OtherEntry f xs (erase v) r (erase t) ∧ stable v t.
  Proof.
    destruct v as [w σ], t as [u τ]. intros Hrun _.
    apply fallback_with_calls in Hrun.
    apply (unavailable_run refer (answer P) ptr (method_entry ptr syms)
      (method_import ptr syms retain) extended_fallback) in Hrun as [[H _] ->].
    split; last apply preserved_refl. by apply (native_external_run select_entry python fallback).
  Qed.

  (* Every completed call projects, even across arbitrary nesting,
     rebinding, reentry and exceptions. A nested C invocation may
     leave fresh provenance records but must restore the outer slots. *)
  Theorem project_calls f xs v r t :
    call low f xs v r t -> installed v ->
    call high f xs (erase v) r (erase t) ∧ stable v t.
  Proof.
    apply (call_induction method_select lifted native P).
    intros g ys w out u. unfold local_dispatch, projected, call.
    change (local_body lifted native P (start_mixed lifted native (select_entry g ys (erase w)) g ys)
        (w,None) out u -> installed w ->
      enter high (select_entry g ys (erase w)) g ys (erase w) out (erase u) ∧ stable w u).
    destruct (select_entry g ys (erase w)) as [key|k|] eqn:Hkey.
    - apply project_frame.
    - destruct (Harity _ _ _ _ Hkey) as [x ->]. apply project_method.
    - apply project_missing.
  Qed.

  Corollary projected_termination f xs v r t :
    stack_terminates generated_methods (Dispatching f xs []) (v,None) r t ->
    installed v ->
    stack_terminates abstract_methods (Dispatching f xs []) (erase v,None) r (erase t) ∧
    stable v t.
  Proof. rewrite !call_termination. by apply project_calls. Qed.

  Corollary nested_slots :
    retains_frame method_select lifted ptr syms retain extended_fallback.
  Proof.
    intros x σ a b hs w r u mid Hlink Hslots Hcall.
    destruct (project_calls _ _ _ _ _ Hcall Hlink) as [_ Hmid].
    destruct (resume_pair (method_body syms Relay) _ _ _ _ _ _ _ eq_refl Hslots Hmid)
      as (τ & Hfree & _). by exists τ.
  Qed.
End Programs.
