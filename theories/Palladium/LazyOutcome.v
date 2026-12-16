From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Condition
  Interop NativeExamples NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionFrame
  ExpressionExact StackProgram Flow FlowExact Conditional ConditionalPlan ConditionalCompiler
  ConditionalExact SavedGlobalModel SavedGlobalProgram LazyModel LazyService.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition selected_answer take bit y w : api_result nat nat :=
  match w with PickInstalled => Returned (pick take 2 y bit) | _ => Raised 7 end.
Definition lazy_inputs y := zip lazy_params (body_inputs [2;y]).

Section Calls.
  Variable take bit : bool.
  Variable y : nat.
  Local Notation api := (lazy_api take bit).
  Local Notation terms :=
    (term_at api (lazy_truth bit) lazy_outer_table (lazy_inputs y)).
  Local Notation obj x := (Returned (ObjectValue x)).
  Local Notation result := (tagged_exit ObjectValue).

  Lemma fetch_target w : terms lazy_target w (obj (selected_target w)) w.
  Proof.
    apply strict_at. eapply exact_global with (name:=12) (key:=target_key)
      (out:=Returned (selected_target w)); [done|apply target_at].
  Qed.

  Lemma eval_fallback :
    terms lazy_fallback EchoInstalled (obj y) EchoInstalled.
  Proof.
    eapply term_call with (fn:=8) (xs:=[y]) (out:=Returned y).
    - apply fetch_target.
    - eapply terms_cons with (x:=y) (out:=Returned []).
      + by apply strict_at, exact_local.
      + done.
    - apply lazy_echo.
  Qed.

  Lemma select_operand w : w ≠ PickAndRaise ->
    terms (lazy_operand take) w (obj (pick take 2 y bit)) EchoInstalled.
  Proof.
    intros Hok. eapply short_at with (x:=2) (b:=bit).
    - by apply strict_at, exact_local.
    - by destruct w; try apply lazy_truth_at.
    - unfold pick. destruct (Bool.eqb take bit); [apply eval_fallback|done].
  Qed.

  Lemma outer_at w :
    terms (lazy_expression take) w (result (selected_answer take bit y w)) EchoInstalled.
  Proof.
    have [->|Hnormal] : w = PickAndRaise ∨ w ≠ PickAndRaise by destruct w; auto.
    - eapply term_argument_raised; first apply fetch_target.
      eapply terms_cons with (x:=2) (out:=Raised 7); first by apply strict_at, exact_local.
      apply terms_raised.
      have Hx : terms (lazy_local "x") PickAndRaise (obj 2) PickAndRaise
        by apply strict_at, exact_local.
      apply (proj2 (test_raised _ _ _ _ _ _ 2 _ _ _ Hx (lazy_truth_at bit PickAndRaise))).
    - eapply term_call with (xs:=[2;pick take 2 y bit]).
      + apply fetch_target.
      + eapply terms_cons with (x:=2) (out:=Returned [pick take 2 y bit]);
          first by apply strict_at, exact_local.
        eapply terms_cons with (x:=pick take 2 y bit) (out:=Returned []);
          [by apply select_operand|done].
      + by destruct w; [apply lazy_picker|done|apply changed_outer].
  Qed.

  (* The checked compiler's frame actually calls the truth service on
     this stack, which in turn executes the descriptor before returning.
     Reentering in the final state finds a unary Echo at the first site
     and therefore raises when the outer call supplies two arguments. *)
  Theorem lazy_outcome w :
    effect_at (call (lazy_calls take bit) 10 [2;y]) w
      (selected_answer take bit y w) EchoInstalled.
  Proof.
    apply (exact_script_call lazy_dispatch binding_api read_bit (lazy_bodies take bit)
      (callbacks (W:=binding_state) (reject_call 7)) Outer); [done| |].
    - exists (lazy_routes take). by destruct take.
    - intros mode post. change (evaluate_routine api read_bit mode
        (generate_routine 0 9 lazy_params lazy_outer_table (lazy_expression take))
        [2;y] w post <-> post (result (selected_answer take bit y w)) EchoInstalled).
      rewrite (generated_source _ _ _ _ _ (lazy_installed take bit)).
      unfold return_term. rewrite (outer_at w). by destruct (selected_answer take bit y w).
  Qed.
End Calls.
