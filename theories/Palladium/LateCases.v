From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop NativeExamples
  NativeStack NativeStackRuns CallStack CallExecution.
From SnakeEyes.Palladium Require Import ExpressionTransition FrameControl StackProgram StackRuns
  StackWP Invocation InvocationEcho SavedGlobalModel LateLookup LateDispatch LateTyping
  LateSafety LateResults.

(* The ordinary specification and the checked binding can be combined
   directly. The read counter changes exactly once on every path. *)
Theorem late_adequacy allowed mutable phase n :
  adequate (Λ:=stack_language (late_program allowed mutable)) NotStuck
    (Dispatching 10 logged_args []) ((phase,n),None)
    (λ out σ, out = logged_answer allowed mutable phase ∧
      σ = (logged_after allowed phase n,pending out) ∧ heap_closed (lookup_heap σ.1) ∧
      Forall (live (lookup_heap σ.1)) (exit_identity out :: 10 :: logged_args)).
Proof.
  apply adequate_alt. intros threads [u err] Hrun.
  destruct (proj1 (adequate_alt _ _ _ _) (late_safe allowed mutable (phase,n))
    _ _ Hrun) as [Hpost Hprogress]. split; last done. intros r rest Hdone.
  destruct (Hpost _ _ Hdone) as (He & Hcall & Hlive).
  apply (logged_at_entry allowed mutable phase n) in Hcall as [-> Hafter].
  cbn [fst snd] in Hafter, He. by subst err u.
Qed.

Theorem late_terminates allowed mutable phase n :
  stack_terminates (late_program allowed mutable)
    (Dispatching 10 logged_args []) ((phase,n),None)
    (logged_answer allowed mutable phase) (logged_after allowed phase n).
Proof. rewrite late_exact call_termination. by apply (logged_at_entry allowed mutable). Qed.

Example effectful_hit n :
  echo_guard false 5 [2] (EchoInstalled,S n) = Some (NativeEntry Echo) ∧
  effect_at (call (late_calls true false) 10 logged_args) (PickInstalled,n)
    (Returned 2) (EchoInstalled,S n).
Proof. split; first done. apply late_at_entry. Qed.

Example callee_lookup_failed mutable n :
  effect_at (call (late_calls false mutable) 10 logged_args) (PickInstalled,n)
    (Raised 7) (PickInstalled,S n).
Proof. apply late_at_entry. Qed.

Example argument_raised mutable n :
  effect_at (call (late_calls true mutable) 10 logged_args) (PickAndRaise,n)
    (Raised 7) (EchoInstalled,S n).
Proof. apply late_at_entry. Qed.

Example changed_implementation n :
  echo_guard true 5 [2] (PickInstalled,n) = Some (NativeEntry Echo) ∧
  echo_guard true 5 [2] (EchoInstalled,S n) = None ∧
  late_select true 5 [2] (EchoInstalled,S n) = NativeEntry Relay ∧
  effect_at (call (late_calls true true) 10 logged_args) (PickInstalled,n)
    (Raised 7) (EchoInstalled,S n).
Proof. do 3 (split; first done). apply late_at_entry. Qed.

(* The captured identity is still 5, but the shortcut that was valid
   before the argument would now return 2 instead of raising. *)
Theorem cached_guard_invalid :
  ¬ invocation_evidence (logged_select true) (echo_guard false)
    (frame_participant (logged_api true) logged_bodies) (callbacks (reject_call 7))
    (call (logged_calls true true)).
Proof.
  intros H. specialize (H 5 [2] (EchoInstalled,1) (NativeEntry Echo) eq_refl
    (Returned 2) (EchoInstalled,1)).
  have Hrelay : logged_select true 5 [2] (EchoInstalled,1) = NativeEntry Relay by done.
  rewrite Hrelay invoke_echo invoke_relay in H.
  have Hbad := proj1 H (conj eq_refl eq_refl).
  rewrite (call_selected (logged_calls true true) 2 [] (EchoInstalled,1)
    OtherEntry eq_refl) native_external_run in Hbad.
  by destruct Hbad.
Qed.
