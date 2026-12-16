From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects CallStack Result Effects EffectTrace Interop NativeExamples
  NativeStack NativeStackRuns CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionProduct ExpressionTransition FrameSteps StackWP StackRuns StackProgram ExpressionExact FrameExact SavedGlobalModel
  SavedGlobalProgram LateLookup LateDispatch LateResults LateTyping PrivateCallbacks PrivateCounter.

Lemma extend_effect_at {W Id Aux A} (op : effect W A Id) w r u (s : Aux) :
  effect_at op w r u -> effect_at (extend_effect op) (w,s) r (u,s).
Proof.
  intros H out [v t]. unfold extend_effect. cbn [fst snd]. rewrite H. naive_solver.
Qed.

(* All three errors use object 7. Only one of them came from calling
   an unsupported object. The log distinguishes the sources without
   changing the public result, the namespace or the global-read count. *)
Definition count_after (allowed mutable : bool) phase k :=
  match allowed, phase, mutable with
  | true, PickInstalled, true => S k
  | _, _, _ => k
  end.

Section Counts.
  Variable allowed mutable : bool.
  Local Notation api := (extend_expression nat (logged_api allowed)).
  Local Notation m := (counted_calls allowed mutable).
  Local Notation actual := (replace_calls api (call m)).
  Local Notation python := (exact_python (logging_choice (S:=nat) (late_select mutable))
    api logged_bodies (callbacks (logging_service count_rejection (reject_call 7)))).

  Lemma counted_switch phase n k :
    effect_at (call m 3 [2]) ((phase,n),k)
      (switch_answer phase) ((EchoInstalled,n),k).
  Proof.
    apply (python SwitchLogged); [done|by eexists; reflexivity|].
    eapply exact_get with (x := 2) (name := 13).
    - apply exact_local. done.
    - apply (exact_literal _ _ _ _ _ trigger_key). done.
    - by apply extend_effect_at, logged_trigger.
  Qed.

  Lemma counted_target n k :
    effect_at (call m 5 [2]) ((EchoInstalled,n),k)
      (logged_target mutable PickInstalled)
      ((EchoInstalled,n),count_after true mutable PickInstalled k).
  Proof.
    intros r [u j]. destruct mutable.
    - rewrite (call_selected (counted_calls allowed true) 5 [2] ((EchoInstalled,n),k)
        (NativeEntry Relay) eq_refl) native_relay_run.
      rewrite (call_selected (counted_calls allowed true) 2 [] ((EchoInstalled,n),k)
        OtherEntry eq_refl) native_external_run.
      unfold logging_service, reject_call. cbn [fst snd count_after logged_target].
      unfold count_rejection. naive_solver.
    - rewrite (call_selected (counted_calls allowed false) 5 [2] ((EchoInstalled,n),k)
        (NativeEntry Echo) eq_refl). apply native_echo_run.
  Qed.

  Theorem counted_at phase n k :
    effect_at (call m 10 logged_args) ((phase,n),k) (logged_answer allowed mutable phase)
      (logged_after allowed phase n,count_after allowed mutable phase k).
  Proof.
    apply (python RunLogged); [done|by eexists; reflexivity|].
    pose proof (exact_global actual target_table (body_locals (logged_bodies RunLogged)
      logged_args) 0 12 target_key ((phase,n),k) _ _ eq_refl
      (extend_effect_at _ _ _ _ k (logged_at allowed phase n))) as Hget.
    have Harg : expression_at actual target_table (body_locals (logged_bodies RunLogged)
        logged_args) switch_call ((phase,S n),k) (tagged_exit ObjectValue (switch_answer phase))
        ((EchoInstalled,S n),k).
    { eapply exact_call with (f := 3) (xs := [2]).
      - apply exact_local. done.
      - eapply exact_cons; [apply exact_local; done|apply exact_no_args].
      - apply counted_switch. }
    have Htarget := counted_target (S n) k.
    destruct allowed; last by apply callee_error.
    destruct phase.
    - eapply exact_call with (xs := [2]); [exact Hget| |exact Htarget].
      eapply exact_cons; [exact Harg|apply exact_no_args].
    - eapply argument_error; [exact Hget|by apply first_error].
    - eapply exact_call with (xs := [2]); [exact Hget| |].
      + eapply exact_cons; [exact Harg|apply exact_no_args].
      + intros r u.
        change (call (counted_calls true mutable) 8 [2] ((EchoInstalled,S n),k) r u <->
          r = Returned 2 ∧ u = ((EchoInstalled,S n),k)).
        rewrite (call_selected (counted_calls true mutable) 8 [2]
          ((EchoInstalled,S n),k) (NativeEntry Echo) eq_refl).
        apply native_echo_run.
  Qed.
End Counts.

Theorem counted_adequacy allowed mutable phase n k :
  adequate (Λ:=stack_language (counted_program allowed mutable)) NotStuck
    (Dispatching 10 logged_args []) (((phase,n),k),None)
    (λ out σ, out = logged_answer allowed mutable phase ∧
      σ = ((logged_after allowed phase n,count_after allowed mutable phase k),pending out) ∧
      k ≤ σ.1.2 ∧ heap_closed (lookup_heap σ.1.1) ∧
      Forall (live (lookup_heap σ.1.1)) (exit_identity out :: 10 :: logged_args)).
Proof.
  apply adequate_alt. intros threads [v err] Hrun.
  destruct (proj1 (adequate_alt _ _ _ _) (counted_safe allowed mutable (phase,n) k)
    _ _ Hrun) as [Hpost Hprogress]. split; last done. intros r rest Hdone.
  destruct (Hpost _ _ Hdone) as (He & Hcall & [_ Hlive] & Hbound).
  apply (counted_at allowed mutable phase n k) in Hcall as [-> Hafter].
  cbn [fst snd] in Hafter, He. by subst err v.
Qed.

Theorem counted_terminates allowed mutable phase n k :
  stack_terminates (counted_program allowed mutable)
    (Dispatching 10 logged_args []) (((phase,n),k),None)
    (logged_answer allowed mutable phase)
    (logged_after allowed phase n,count_after allowed mutable phase k).
Proof. rewrite call_termination. by apply counted_at. Qed.

(* Equal observable exits from the two failures do not determine
   how often the native service ran. *)
Example descriptor_or_fallback n k :
  effect_at (call (counted_calls true true) 10 logged_args)
    ((PickAndRaise,n),k) (Raised 7) ((EchoInstalled,S n),k) ∧
  effect_at (call (counted_calls true true) 10 logged_args)
    ((PickInstalled,n),k) (Raised 7) ((EchoInstalled,S n),S k).
Proof. split; apply counted_at. Qed.
