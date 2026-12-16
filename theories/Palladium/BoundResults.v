From Stdlib Require Import String Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Methods Interop NativeExamples
  NativeStack NativeStackRuns CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  FrameSteps FrameStackRuns StackProgram ExpressionExact FrameExact CapturedMethod
  SavedGlobalModel SavedGlobalProgram BoundGraph BoundDescriptor BoundProgram.

Local Open Scope string_scope.
Local Notation python := (exact_python method_dispatch method_api method_bodies
  (callbacks (reject_call 7))).

Definition method_answer phase : api_result nat nat :=
  match phase with PickInstalled => Returned 2 | _ => Raised 7 end.
Definition method_after (w : method_world) := change_method (allocate_wrapper w).

Lemma switch_method_at w :
  effect_at (call method_calls 3 [2]) w (switch_answer w.1) (change_method w).
Proof.
  apply (python MethodSwitch); [done|by eexists; reflexivity|].
  eapply exact_get with (x := 2) (name := 13).
  - apply exact_local. done.
  - apply (exact_literal _ _ _ _ _ trigger_key). done.
  - apply replace_target_at.
Qed.

(* A registered wrapper prepends its captured receiver to each call.
   This works even when the caller supplies that same receiver again. *)
Theorem bound_invoke phase history obj fn y :
  registered_method obj history = Some fn ->
  ∀ r after, call method_calls obj [y] (phase,history) r after <->
    call method_calls fn [2;y] (phase,history) r after.
Proof.
  intros Hreg r after.
  have Hrecent : 20 ≤ obj.
  { clear r after. induction history as [|old rest IH]; first done.
    cbn [registered_method] in Hreg. destruct (Nat.eqb obj (fresh_wrapper rest)) eqn:H.
    - apply Nat.eqb_eq in H. unfold fresh_wrapper in H. lia.
    - by apply IH. }
  have Hnames : NoDup ["value"].
  { rewrite NoDup_cons elem_of_nil NoDup_nil. tauto. }
  apply (adapter_call method_api method_bodies method_dispatch (callbacks (reject_call 7))
    (BoundForward fn) 18 ["value"] (Target fn (Some 2)) eq_refl Hnames _ _ _ _ _); last done.
  rewrite /method_dispatch. do 4 (rewrite bool_decide_false; last (intros [H _]; lia)).
  rewrite bool_decide_true; last done. by cbn [snd]; rewrite Hreg.
Qed.

Lemma original_method_at w y :
  effect_at (call method_calls 5 [2;y]) w (Returned 2) w.
Proof.
  apply (python OriginalBody); [done|by eexists; reflexivity|].
  apply exact_local. done.
Qed.

Lemma replacement_method_at w :
  effect_at (call method_calls 8 [2;2]) w (Raised 7) w.
Proof.
  apply (python ReplacementBody); [done|by eexists; reflexivity|].
  eapply exact_call with (f := 2) (xs := []).
  - apply exact_local. done.
  - apply exact_no_args.
  - intros r u. change (call method_calls 2 [] w r u <-> r = Raised 7 ∧ u = w).
    by rewrite (call_selected method_calls 2 [] w OtherEntry eq_refl) native_external_run.
Qed.

Definition delegates_to_original phase :=
  match phase with EchoInstalled => false | _ => true end.

Lemma wrapper_method_at phase history :
  effect_at (call method_calls (fresh_wrapper history) [2])
    (EchoInstalled,phase::history)
    (if delegates_to_original phase then Returned 2 else Raised 7)
    (EchoInstalled,phase::history).
Proof.
  intros r after.
  have Hreg : registered_method (fresh_wrapper history) (phase::history) =
    Some (selected_target phase) by cbn [registered_method]; rewrite Nat.eqb_refl.
  rewrite (bound_invoke _ _ _ _ _ Hreg).
  destruct phase; [apply original_method_at|apply original_method_at|apply replacement_method_at].
Qed.

(* The function and receiver are captured before switch runs. On an
   argument error the method has already been allocated and the class
   change is visible, but no call of the wrapper takes place. *)
Theorem bound_outer_at phase history :
  effect_at (call method_calls 10 method_args) (phase,history)
    (method_answer phase) (method_after (phase,history)).
Proof.
  apply (python MethodOuter); [done|by eexists; reflexivity|].
  have Hbind : expression_at actual_method target_table
      (body_locals (method_bodies MethodOuter) method_args)
      (Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0)) (phase,history)
      (tagged_exit ObjectValue (Returned (fresh_wrapper history))) (phase,phase::history).
  { eapply exact_get with (x := 2) (name := 12).
    - apply exact_local. done.
    - apply (exact_literal _ _ _ _ _ target_key). done.
    - apply bind_target_at. }
  have Harg : expression_at actual_method target_table
      (body_locals (method_bodies MethodOuter) method_args) switch_call
      (phase,phase::history) (tagged_exit ObjectValue (switch_answer phase))
      (EchoInstalled,phase::history).
  { eapply exact_call with (f := 3) (xs := [2]).
    - apply exact_local. done.
    - eapply exact_cons; [apply exact_local; done|apply exact_no_args].
    - apply switch_method_at. }
  have Hinvoke := wrapper_method_at phase history.
  destruct phase.
  - eapply exact_call with (xs := [2]); [exact Hbind| |exact Hinvoke].
    eapply exact_cons; [exact Harg|apply exact_no_args].
  - eapply argument_error; [exact Hbind|by apply first_error].
  - eapply exact_call with (xs := [2]); [exact Hbind| |exact Hinvoke].
    eapply exact_cons; [exact Harg|apply exact_no_args].
Qed.
