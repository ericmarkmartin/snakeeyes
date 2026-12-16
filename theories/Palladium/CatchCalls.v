From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack Interop
  NativeExamples NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionCalls
  ExpressionEffects ExpressionExact ExpressionFrame FrameControl StackFailure StatementTrace
  Statements CatchHeap CatchProgram.

Local Open Scope nat_scope.

Definition call_answer (s : handler_stack nat) f x : api_result nat nat :=
  if bool_decide (f = 8) then Returned x else
    match visible_handler s with Some _ => Raised 17 | None => Raised 13 end.
Definition call_after (s : handler_stack nat) f w :=
  if bool_decide (f = 8) then w else
    match visible_handler s with
    | Some e => if Nat.eqb e 13 then mark_context FailedGuard w else w
    | None => w
    end.

Lemma checked_call s f x w :
  effect_at (call (checked_calls s) f [x]) w (call_answer s f x) (call_after s f w).
Proof.
  rewrite /call_answer /call_after. case_bool_decide as Hf.
  - subst f. have Hsel : resolve (checked_calls s) 8 [x] w = NativeEntry Echo by done.
    intros r t. rewrite (call_selected _ _ _ _ _ Hsel). apply native_echo_run.
  - have Hsel : resolve (checked_calls s) f [x] w = OtherEntry.
    { change (route_guard f [x] w = OtherEntry). unfold route_guard. case_bool_decide; naive_solver. }
    intros r t. rewrite (call_selected _ _ _ _ _ Hsel).
    rewrite (native_external_run route_guard (frame_participant catch_api no_frames)
      (rejected_call (call_failure s))).
    rewrite /rejected_call /call_failure. destruct (visible_handler s) as [e|].
    + split; first by intros (a & [-> ->] & ->).
      intros [-> ->]. by exists 17.
    + split; first by intros (a & [-> ->] & ->).
      intros [-> ->]. by exists 13.
Qed.

Section Target.
  Variable names : list string.
  Local Notation locals xs := (zip names (body_inputs xs)).

  Lemma guard_call_for s xs fn arg f x w :
    fetch fn (locals xs) = Some (ObjectValue f) ->
    fetch arg (locals xs) = Some (ObjectValue x) ->
    effect_at (statement_expression (effective s) catch_table names
        (return_call fn arg) xs) w (call_answer s f x) (call_after s f w).
  Proof.
    intros Hf Hx. apply object_expression_at.
    eapply exact_call with (f:=f) (mid:=w) (xs:=[x]) (ready:=w).
    - by apply exact_local.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - apply checked_call.
  Qed.

  Lemma handler_call_for s xs fn arg f x w :
    fetch fn (locals xs) = Some (ObjectValue f) ->
    fetch arg (locals xs) = Some (ObjectValue x) ->
    transition_at (evaluate_statement effective checked_context catch_table s names
        (return_argument fn arg) xs) w (xs,call_answer s f x) (call_after s f w).
  Proof.
    intros Hf Hx [ys r] t.
    change (ys = xs ∧ statement_expression (effective s) catch_table names
      (return_call fn arg) xs w r t <->
        (ys,r) = (xs,call_answer s f x) ∧ t = call_after s f w).
    rewrite (guard_call_for _ _ _ _ _ _ _ Hf Hx). naive_solver.
  Qed.
End Target.

Local Notation locals xs := (zip catch_names (body_inputs xs)).

Lemma guard_call_exact s xs fn arg f x w :
  fetch fn (locals xs) = Some (ObjectValue f) ->
  fetch arg (locals xs) = Some (ObjectValue x) ->
  effect_at (statement_expression (effective s) catch_table catch_names
      (return_call fn arg) xs) w (call_answer s f x) (call_after s f w).
Proof. apply guard_call_for. Qed.

Lemma handler_call_exact s xs fn arg f x w :
  fetch fn (locals xs) = Some (ObjectValue f) ->
  fetch arg (locals xs) = Some (ObjectValue x) ->
  transition_at (evaluate_statement effective checked_context catch_table s catch_names
      (return_argument fn arg) xs) w (xs,call_answer s f x) (call_after s f w).
Proof. apply handler_call_for. Qed.
