From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionIdentity FrameControl
  FrameSteps FrameStackRuns StackProgram CallbackFrames.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback NativeStart.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  TraceBounds PolicyAllocations CallbackExecution.

Local Open Scope nat_scope.

(* The bound counts native argument pairs. A Python replacement
   executes a frame on this same machine and needs no Caesium slots.
   An Echo implemented in Python returns an owned reference without
   invoking the generated implementation's increment import. *)
Definition charge_pair (python : bool) n := if python then n else S n.

Section Bounds.
  Context {W Id Frame Aux : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable err : Id.
  Variable code : callback -> Id.
  Variable enabled : PythonCallbacks.policy W Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.

  Local Notation dispatch := (PythonCallbacks.select choose enabled).
  Local Notation frames := (PythonCallbacks.extend bodies code).
  Local Notation fail := (reject_call (W:=W) err).
  Local Notation p := (generated_methods dispatch api frames fail ptr syms retain).
  Local Notation m := (stack_semantics p).
  Local Notation select := (method_select (Aux:=Aux) dispatch).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation host := (frame_participant lifted frames).
  Local Notation fallback := (extended_fallback (Aux:=Aux) fail).
  Local Notation native := (methods ptr syms retain fallback).
  Local Notation trace f xs := (nested_bound syms (call m f xs)).

  Lemma policy_echo f x w aux :
    choose f [x] w = NativeEntry Echo ->
    trace f [x] (w,aux) (charge_pair (enabled Echo f x w) 0) (Returned x)
      (if enabled Echo f x w then (w,aux) else retain x (w,aux)).
  Proof.
    intros H.
    have Hsel := PythonCallbacks.redirected choose enabled Echo f x w H.
    destruct (enabled Echo f x w).
    - apply nested_local. intros σ r t.
      rewrite (call_selected m f [x] ((w,aux),σ) _ Hsel)
        (executed_python select lifted frames native).
      apply identity_execution.
    - split.
      + split; last done. by apply (bound_echo select host ptr syms retain fallback).
      + intros σ Hlink r u τ.
        rewrite (call_selected m f [x] ((w,aux),σ) _ Hsel)
          (execute_echo select host ptr syms retain fallback _ _ _ _ _ _ _ Hlink).
        intros (_ & _ & a & b & hs & Hslots & Hfree).
        exact (pair_records _ _ _ _ _ _ _ _ _ 0 Hslots (eq_sym (Nat.add_0_r _)) Hfree).
  Qed.

  Lemma policy_relay f x w aux n out t :
    choose f [x] w = NativeEntry Relay ->
    trace x [] (w,aux) n out t ->
    trace f [x] (w,aux) (charge_pair (enabled Relay f x w) n) out t.
  Proof.
    intros H Hnext.
    have Hsel := PythonCallbacks.redirected choose enabled Relay f x w H.
    destruct (enabled Relay f x w).
    - eapply nested_redirect; last exact Hnext. intros σ r u.
      rewrite (call_selected m f [x] ((w,aux),σ) _ Hsel)
        (executed_python select lifted frames native).
      exact (forward_execution (replace_calls lifted (call m)) (code Relay) x ((w,aux),σ) r u).
    - destruct Hnext as [[Hnext _] Hcount]. split.
      + split; last done. by apply (bound_relay select host ptr syms retain fallback).
      + intros σ Hlink r u τ.
        rewrite (call_selected m f [x] ((w,aux),σ) _ Hsel)
          (execute_relay select host ptr syms retain fallback _ _ _ _ _ _ _ Hlink).
        intros (a & b & hs & mid & Hslots & Hcall & Hfree).
        exact (pair_records _ _ _ _ _ _ _ _ _ n Hslots
          (Hcount (entry_state σ hs) Hlink _ _ _ Hcall) Hfree).
  Qed.

  Lemma policy_unregistered f xs w aux :
    choose f xs w = OtherEntry ->
    trace f xs (w,aux) 0 (Raised err) (w,aux).
  Proof.
    intros H. apply nested_local. intros σ r [[u next] τ].
    have Hsel := PythonCallbacks.unregistered choose enabled f xs w H.
    rewrite (call_selected m f xs ((w,aux),σ) _ Hsel)
      (unavailable_run select host ptr (method_entry ptr syms)
        (method_import ptr syms retain) fallback).
    change ((((r = Raised err ∧ u = w) ∧ next = aux) ∧ τ = σ) <->
      r = Raised err ∧ ((u,next),τ) = ((w,aux),σ)). naive_solver.
  Qed.
End Bounds.
