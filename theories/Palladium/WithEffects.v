From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager Interop.
From SnakeEyes.Palladium Require Import Expression ManagerStack GetterHeap ManagerHeap
  ManagerMethod ManagerOutcome WithSource WithExamples.

Local Open Scope nat_scope.

(* Isolate the actual suite action. The statement's body call sees
   the bound identity, including when it differs from the input. *)
Lemma inline_context {W Slot} (api : expression_runtime W nat)
    (model : context_model W nat Slot nat) form x f y w out u :
  with_context model (suite_expression api (timed_source form) [x;f]) y w out u <->
  with_context model (λ v, call_object api f [v]) y w out u.
Proof.
  split; intros H;
    destruct H as [err after Hsetup|saved v entered reason mid r after Hsetup Hb Hexit].
  - by apply SetupFailed.
  - eapply (RunBody _ _ _ _ saved v entered reason mid); [done|by apply shadowed_suite in Hb|done].
  - by apply SetupFailed.
  - eapply (RunBody _ _ _ _ saved v entered reason mid); [done|by apply shadowed_suite|done].
Qed.

Definition header_action {W} (api : expression_runtime W nat) form x :=
  match form with DirectHeader => succeed x | FieldHeader => lookup_field api x 6 end.

Lemma timed_trace {W Slot} (api : expression_runtime W nat)
    (model : context_model W nat Slot nat) form x f w out u :
  evaluate_with api (timed_source form) [x;f] model w out u <->
  chain (header_action api form x)
    (with_context model (λ v, call_object api f [v])) w out u.
Proof.
  have Hacquire r mid :
    acquire_expression api (timed_source form) [x;f] w r mid <->
      header_action api form x w r mid.
  { destruct form; [apply direct_header|apply field_header]. }
  rewrite /evaluate_with /chain. split.
  - intros ([y|e] & mid & Ha & Hnext); apply Hacquire in Ha.
    + exists (Returned y),mid. split; first done. by apply inline_context in Hnext.
    + by exists (Raised e),mid.
  - intros ([y|e] & mid & Ha & Hnext); apply Hacquire in Ha.
    + exists (Returned y),mid. split; first done. by apply inline_context.
    + by exists (Raised e),mid.
Qed.

Definition timed_outcome c form w :=
  match form with
  | DirectHeader => manager_outcome c w
  | FieldHeader =>
      match w with Installed true => Raised 11 | _ => later_outcome c end
  end.

Definition timed_action c form :=
  evaluate_with (managed_api c outer_scope) (timed_source form) [2;7]
    (stack_context (manager_program_at c) outer_scope (manager_config c)).

Theorem timed_answer c form w : effect_at (timed_action c form) w (timed_outcome c form w) Replaced.
Proof.
  intros out u. rewrite /timed_action timed_trace. destruct form.
  - apply (chain_success_at _ _ 2 w w); [by intros|apply method_effect].
  - destruct w as [abort|].
    + destruct abort.
      * apply chain_error_at. exact (entry_effect (Installed true)).
      * apply (chain_success_at _ _ 2 _ Replaced); [exact (entry_effect (Installed false))|apply later_manager].
    + apply (chain_success_at _ _ 2 _ Replaced); [exact (entry_effect Replaced)|apply later_manager].
Qed.

Example lookup_timing_matters :
  timed_outcome BodyReturns DirectHeader (Installed false) = Returned (Completed 2) ∧
  timed_outcome BodyReturns FieldHeader (Installed false) = Raised 13.
Proof. done. Qed.
