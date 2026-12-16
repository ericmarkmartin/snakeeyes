From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Errors.
From SnakeEyes.Palladium Require Import Named Expression ExpressionCalls ExpressionFrame
  Statements CatchPattern CatchDecision CatchJobs CatchTrace CatchHeap CatchProgram CatchCalls.

Local Open Scope nat_scope.

Definition first_decision f x : api_result bool nat * link_world :=
  if bool_decide (f = 8) then
    match check_pattern (catch_view caught) unlinked is_error_class x with
    | Some xs => (Returned (accepts (catch_view caught) unlinked 31 xs),unlinked)
    | None => (Raised 16,mark_context InvalidType unlinked)
    end
  else (Raised 17,mark_context FailedGuard unlinked).

Section Target.
  Variable names : list string.
  Definition guard_target fn arg :=
    statement_expression (effective caught) catch_table names (return_call fn arg).
  Definition guard_test fn arg := test_catch (catch_model caught) 13 (guard_target fn arg).

  Lemma target_exact_for xs fn arg f x :
    fetch fn (zip names (body_inputs xs)) = Some (ObjectValue f) ->
    fetch arg (zip names (body_inputs xs)) = Some (ObjectValue x) ->
    effect_at (guard_test fn arg xs) unlinked (first_decision f x).1 (first_decision f x).2.
  Proof.
    intros Hf Hx. have Htarget := guard_call_for names caught xs fn arg f x unlinked Hf Hx.
    rewrite /call_answer /call_after in Htarget. unfold first_decision.
    case_bool_decide; last by apply chain_error_at.
    eapply chain_success_at with (value:=x) (mid:=unlinked); first done.
    intros r u. unfold decide_catch.
    cbn [catch_model exception_classes test_class invalid_target].
    destruct (check_pattern _ _ _ x) as [classes|]; cbn [fst snd].
    - split; [by intros [_ [-> ->]]|intros [-> ->]; by split].
    - split; first by intros [_ (e & [-> ->] & ->)].
      intros [-> ->]. split; first done. by exists 16.
  Qed.

End Target.

Definition expression_target := guard_target catch_names.
Definition target_test := guard_test catch_names.

Lemma target_exact xs fn arg f x :
  fetch fn (zip catch_names (body_inputs xs)) = Some (ObjectValue f) ->
  fetch arg (zip catch_names (body_inputs xs)) = Some (ObjectValue x) ->
  effect_at (target_test fn arg xs) unlinked (first_decision f x).1 (first_decision f x).2.
Proof. apply target_exact_for. Qed.

Lemma test_cause xs fn arg f x e u :
  fetch fn (zip catch_names (body_inputs xs)) = Some (ObjectValue f) ->
  fetch arg (zip catch_names (body_inputs xs)) = Some (ObjectValue x) ->
  target_test fn arg xs unlinked (Raised e) u -> context_of u e = Some 13.
Proof.
  intros Hf Hx H. apply (target_exact xs fn arg f x Hf Hx) in H.
  unfold first_decision in H. case_bool_decide.
  - destruct (check_pattern _ _ _ _) as [classes|]; first by destruct H as [[=] _].
    by destruct H as [[= ->] ->].
  - by destruct H as [[= ->] ->].
Qed.
