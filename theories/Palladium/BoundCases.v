From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop CallStack.
From SnakeEyes.Palladium Require Import ExpressionTransition StackWP StackRuns
  SavedGlobalModel BoundGraph BoundProgram BoundSafety BoundResults.

Theorem bound_method_adequacy phase history :
  adequate (Λ:=stack_language method_program) NotStuck
    (Dispatching 10 method_args []) ((phase,history),None)
    (λ out σ, out = method_answer phase ∧
      σ = (method_after (phase,history),pending out) ∧ heap_closed (method_heap σ.1) ∧
      Forall (live (method_heap σ.1)) (exit_identity out :: 10 :: method_args)).
Proof.
  apply adequate_alt. intros threads [u err] Hrun.
  destruct (proj1 (adequate_alt _ _ _ _) (bound_method_safe (phase,history))
    _ _ Hrun) as [Hpost Hprogress]. split; last done. intros r rest Hdone.
  destruct (Hpost _ _ Hdone) as (He & Hcall & Hlive).
  apply (bound_outer_at phase history) in Hcall as [-> Hafter].
  cbn [fst snd] in Hafter, He. by subst err u.
Qed.

Theorem bound_method_terminates phase history :
  stack_terminates method_program (Dispatching 10 method_args []) ((phase,history),None)
    (method_answer phase) (method_after (phase,history)).
Proof. rewrite call_termination. by apply bound_outer_at. Qed.

(* Compose two entries with no reset of the namespace or allocation
   history. The second lookup selects the replacement and its call
   of the non-callable value propagates exception 7. *)
Example two_method_reads :
  stack_terminates method_program (Dispatching 10 method_args []) ((PickInstalled,[]),None)
    (Returned 2) (EchoInstalled,[PickInstalled]) ∧
  stack_terminates method_program (Dispatching 10 method_args [])
    ((EchoInstalled,[PickInstalled]),None) (Raised 7)
    (EchoInstalled,[EchoInstalled;PickInstalled]).
Proof. split; apply bound_method_terminates. Qed.

Example switch_raised history :
  effect_at (call method_calls 10 method_args) (PickAndRaise,history)
    (Raised 7) (EchoInstalled,PickAndRaise::history).
Proof. apply bound_outer_at. Qed.

(* Looking up target after evaluating the argument would incorrectly
   turn the successful first invocation into an error. *)
Theorem delayed_lookup_changes_result history :
  let w := (EchoInstalled,PickInstalled::history) in
  effect_at (call method_calls (fresh_wrapper history) [2]) w (Returned 2) w ∧
  ¬ call method_calls (selected_target w.1) [2;2] w (Returned 2) w.
Proof.
  intros w. split; first apply wrapper_method_at.
  intros H. apply replacement_method_at in H as [H _]. discriminate.
Qed.
