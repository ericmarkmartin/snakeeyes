From Stdlib Require Import String.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples Participants
  CallExecution ExceptionStack ContextManager Errors.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionFrame
  FrameControl StackFailure StatementSlots Statements StatementCheck StatementRecovery
  StatementCalls StatementRaise CatchDecision CatchPattern CatchJobs CatchSource CatchHeap
  CatchProgram CatchCalls CatchGuards CatchResult.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeFallback NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackBounds
  GetterHistory ManagerBounds WithHistory StatementHistory CatchBindings CatchHistory.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Newest Py_IncRef first. No method has been entered yet when
   the target expression itself goes through the failing fallback. *)
Definition catch_log c (log : list nat) :=
  match c with
  | BodySuccess => 13::log
  | ExactHit => 13::31::log
  | TupleHit => 13::34::log
  | LaterHit => 30::30::32::log
  | NoHit => 32::35::log
  | InvalidMember => 36::log
  | NestedMember => 37::log
  | TargetFailure => log
  end.

Definition after_first c : nat :=
  match c with ExactHit | TupleHit | LaterHit | NoHit => 1 | _ => 0 end.
Definition arm_space c :=
  match c with BodySuccess => 0 | _ => Nat.max (guard_slots (probe_fn c)) (after_first c) end.
Definition catch_space c := Nat.max (guard_slots (body_fn c)) (arm_space c).

Section Retains.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation api := (catch_effective ptr syms).
  Local Notation model := (catch_context ptr syms).
  Local Notation sem t := (evaluate_statement api model catch_table t catch_names).
  Local Notation arms := (clauses_effect api model catch_table inactive_unavailable
    catch_policy_at catch_scope catch_names).
  Local Notation locals xs := (zip catch_names (body_inputs xs)).
  Local Notation hist := (history syms).

  Lemma method_return s xs fn arg f x log :
    fetch fn (locals xs) = Some (ObjectValue f) ->
    fetch arg (locals xs) = Some (ObjectValue x) ->
    hist (sem s (return_argument fn arg) xs) (unlinked,log)
      (guard_slots f) (xs,call_answer s f x)
      (call_after s f unlinked,guard_log f x log).
  Proof.
    apply (method_return_for ptr syms catch_names).
  Qed.

  Lemma arms_history c log :
    c ≠ BodySuccess ->
    hist (arms 13 first_arm (catch_args c)) (unlinked,log) (arm_space c) (catch_result c)
      (catch_after c,catch_log c log).
  Proof.
    intros Hfail.
    have Hfirst := guard_test_history ptr syms (catch_args c) "probe" "first"
      (probe_fn c) (first_pattern c) log eq_refl eq_refl.
    have Hsecond := guard_test_history ptr syms (catch_args c) "echo" "second" 8
      (next_pattern c) (first_pattern c::log) eq_refl eq_refl.
    have Hhit := method_return caught (catch_args c) "echo" "x" 8 13
      (first_pattern c::log) eq_refl eq_refl.
    have Hlate := method_return caught (catch_args c) "echo" "second" 8 (next_pattern c)
      (next_pattern c::first_pattern c::log) eq_refl eq_refl.
    have Hsize : arm_space c = Nat.max (guard_slots (probe_fn c)) (after_first c)
      by destruct c.
    rewrite Hsize. apply (history_select syms _ _ _ _ _ _ _ _ _ _ _ _ Hfirst).
    destruct c.
    - done.
    - exact Hhit.
    - exact Hhit.
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 1 _ _ Hsecond). exact Hlate.
    - apply (history_select syms _ _ _ _ _ _ _ _ _ 0 _ _ Hsecond).
      apply history_local. intros σ r u. by apply raise_same.
    - done.
    - done.
    - done.
  Qed.

  Theorem catch_history c log :
    hist (catch_concrete ptr syms (catch_args c)) (unlinked,log) (catch_space c)
      (catch_result c) (catch_after c,catch_log c log).
  Proof.
    have Hfirst := method_return catch_scope (catch_args c) "fail" "x"
      (body_fn c) 13 log eq_refl eq_refl.
    apply (history_attempt syms (sem catch_scope (return_argument "fail" "x"))
      (λ e, arms e first_arm) (catch_args c) _ _ _ _ (arm_space c) _ _ Hfirst).
    destruct c; first by apply history_local.
    all: apply arms_history; discriminate.
  Qed.
End Retains.

Lemma catch_space_limit c : catch_space c ≤ 1.
Proof. destruct c; by repeat constructor. Qed.
