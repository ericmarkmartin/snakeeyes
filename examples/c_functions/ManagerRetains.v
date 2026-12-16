From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack.
From SnakeEyes.Palladium Require Import ExpressionProduct FrameControl StackProgram PrivateExample
  GetterHeap ManagerHeap ManagerMethod ManagerMethodSteps ManagerReductions.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerCallbacks ManagerBounds.

Local Open Scope nat_scope.

Definition saved_log (enabled : bool) (obj : nat) log := if enabled then obj :: log else log.
Definition slot_count (enabled : bool) := if enabled then 1 else 0.

Section History.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation lifted := (extended_api (Aux:=list nat) manager_api).
  Local Notation choose := (method_select (Aux:=list nat) (manager_dispatch c)).
  Local Notation fail t := (extended_fallback (Aux:=list nat)
    (reject_call (W:=access_state) (scoped_error t))).
  Local Notation host := (frame_participant lifted manager_bodies).
  Local Notation native t := (methods ptr syms log_hold (fail t)).
  Local Notation direct t := (stack_semantics (mixed choose host (native t))).
  Local Notation p t := (compiled_manager ptr syms c t).
  Local Notation invoke t := (call (stack_semantics (p t))).

  Lemma compiled_entry t w log σ :
    effect_at (invoke t 3 []) ((w,log),σ) (entry_reply w) ((Replaced,log),σ).
  Proof.
    intros r u. rewrite compiled_manager_runs.
    exact (value_method choose lifted (native t) ((w,log),σ) (entry_reply w) ((Replaced,log),σ)
      eq_refl (extend_effect_at _ _ _ _ σ (extend_effect_at _ _ _ _ log (entry_effect w))) r u).
  Qed.

  Lemma saved_redirect t cls obj tb v r u :
    invoke t 5 [cls;obj;tb] v r u <-> invoke t 8 [obj] v r u.
  Proof.
    rewrite !compiled_manager_runs.
    exact (saved_method choose lifted (native t) cls obj tb v eq_refl r u).
  Qed.

  Lemma unusable t f xs (v : manager_memory) :
    choose f xs v = OtherEntry ->
    effect_at (invoke t f xs) v (Raised (scoped_error t)) v.
  Proof.
    destruct v as [[w log] σ]. intros Hsel r [[u hist] τ].
    rewrite compiled_manager_runs (call_selected (direct t) _ _ _ _ Hsel)
      (unavailable_run choose host ptr (method_entry ptr syms)
        (method_import ptr syms log_hold) (fail t)).
    unfold extended_fallback, extend_effect, reject_call. cbn [fst snd]. naive_solver.
  Qed.

  (* A resolved Echo records one increment. An unavailable callable
     never enters C and leaves the entire native state untouched. *)
  Lemma unary_history t f obj w log (enabled : bool) :
    manager_dispatch c f [obj] w =
      (if enabled then NativeEntry Echo else OtherEntry) ->
    history syms (invoke t f [obj]) (w,log) (slot_count enabled)
      (native_response enabled t obj) (w,saved_log enabled obj log).
  Proof.
    destruct enabled; intros Hsel.
    - apply (history_redirect _ _ (call (direct t) f [obj]) _ (w,log)).
      + intros σ r u. by rewrite compiled_manager_runs.
      + by apply (bound_echo choose host ptr syms log_hold (fail t)).
    - apply history_local. intros σ. by apply unusable.
  Qed.
End History.
