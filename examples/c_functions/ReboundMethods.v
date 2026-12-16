From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager Errors.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionFrame
  ExpressionProduct FrameControl StackFailure StackProgram ManagerStack ManagerProjection
  ManagerSimple ManagerTrace StatementSlots Statements StatementCheck StatementRecovery
  StatementCalls StatementRaise StatementFinally WithTail CatchSlot CatchDecision CatchPattern
  CatchJobs CatchSource CatchHeap CatchProgram CatchCalls CatchGuards CatchResult CatchLocalTrace
  ReboundProgram ReboundEffects ReboundTrace.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerBounds WithHistory StatementHistory ScopeHistory ReboundBinding.

Local Open Scope nat_scope.

(* Select the ordinary Python frames on the real mixed stack. Each
   frame makes a nested call to the generated Echo body. Only the
   latter consumes temporary space or records a retained identity. *)
Section ManagerCalls.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (rebound_stack_c ptr syms).
  Local Notation m := (stack_semantics (p catch_scope)).
  Local Notation select := (method_select (Aux:=list nat) rebound_route).
  Local Notation python := (frame_participant rebound_interpreter rebound_bodies).
  Local Notation fallback :=
    (extended_fallback (Aux:=list nat) (reject_call (W:=link_world) 13)).
  Local Notation native := (methods ptr syms log_hold fallback).
  Local Notation hist := (history syms).

  Lemma nested_echo w x log :
    hist (call m 8 [x]) (w,log) 1 (Returned x) (w,x::log).
  Proof. by apply (bound_echo select python ptr syms log_hold fallback). Qed.

  Lemma first_failure w log :
    hist (call m 14 [42]) (w,log) 0 (Raised 13) (w,log).
  Proof.
    apply history_local. intros σ r [[u l] τ].
    have Hsel : resolve m 14 [42] ((w,log),σ) = OtherEntry by done.
    rewrite (call_selected _ _ _ _ _ Hsel).
    rewrite (unavailable_run select python ptr (method_entry ptr syms)
      (method_import ptr syms log_hold) fallback).
    rewrite /extended_fallback /extend_effect /reject_call.
    cbn [fst snd]. split; first by intros [[[-> ->] ->] ->].
    by intros [-> [= -> -> ->]].
  Qed.

  Variable suppress : bool.
  Local Notation config := (rebound_managers suppress).
  Local Notation model := (rebound_context ptr syms suppress caught).

  Lemma nested_entry w log :
    hist (enter_context model 42) (w,log) 1 (Returned (46,6)) (w,6::log).
  Proof.
    apply (history_entry_success syms model 42 _ 0 44 46 (w,log) 1).
    - apply history_local. intros σ.
      have Hd : no_binding_needed config by apply overlay_direct; apply rebound_direct.
      have Hbind := direct_binding_exact config p caught Hd.
      apply (capture_at _ _ _ _ _ ((w,log),σ) ((w,log),σ)).
      + intros r t. by rewrite Hbind.
      + intros r t. by rewrite Hbind.
      + done.
    - apply (history_redirect syms _ (call m 8 [6]) _ (w,log)).
      + intros σ. apply (rebound_entry_method select rebound_interpreter native _ eq_refl).
      + apply nested_echo.
  Qed.

  Lemma nested_reply w log :
    hist (invoke_exit model 46 (Handling 13 31 13 None))
      (w,log) 1 (Returned 13) (w,13::log).
  Proof.
    apply (history_redirect syms _ (call m 8 [13]) _ (w,log)).
    - intros σ. apply (rebound_exit_method select rebound_interpreter native 31 13 12 _ eq_refl).
    - apply nested_echo.
  Qed.

  Lemma nested_exit w log :
    hist (leave_context model 46 (Raised 13)) (w,log)
      1 (rebound_verdict suppress) (w,13::log).
  Proof.
    pose (run := λ v, invoke_exit model 46 (exit_args model v (@Raised nat nat 13)) v).
    pose (finish := λ reply, finish_exit model 46 (@Raised nat nat 13) reply).
    apply (history_compose syms run finish _ 1 (Returned 13) (w,13::log) 0).
    - apply nested_reply.
    - apply history_local. intros σ out [[u hist'] τ]. split.
      + intros (b & [[z xs] ρ] & [[-> Hz] [Hlog Hmem]] & -> & Hsame).
        cbn [fst snd erase] in Hz,Hlog,Hmem. subst z xs ρ.
        split; first by destruct suppress. by inversion Hsame.
      + intros [-> [= -> -> ->]]. exists (Returned suppress),((w,13::log),σ).
        by destruct suppress.
  Qed.
End ManagerCalls.
