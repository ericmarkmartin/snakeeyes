From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop HookOverride.
From SnakeEyes.Iris Require Import Ownership HookOverride.
From SnakeEyes.Palladium Require Import Language FrameExecution Expression ExpressionMachine
  ExpressionEffects ExpressionTransition ExpressionLinkSafety.

(* Callable 2 executes the forwarding frame. Callable 3 is an abstract
   native callback. It can return itself or raise exception 7. Each
   exit records a different change to a runtime counter. *)
Definition counter_choice (f : nat) (xs : list nat) : destination unit unit :=
  match xs with
  | [] => if Nat.eqb f 3 then NativeEntry tt else OtherEntry
  | [_] => if Nat.eqb f 2 then PythonFrame tt else OtherEntry
  | _ => OtherEntry
  end.
Definition counter_callback : effect nat nat nat :=
  λ w out after, (out = Returned 3 ∧ after = S w) ∨ (out = Raised 7 ∧ after = S (S w)).
Definition counter_fallback : effect nat nat nat :=
  λ w out after, out = Raised 7 ∧ after = w.
Definition counter_body (k : destination unit unit) : positional nat nat nat :=
  λ _ xs, match k with
    | PythonFrame _ =>
        match xs with
        | [x] => if Nat.eqb x 3 then counter_callback else counter_fallback
        | _ => counter_fallback
        end
    | NativeEntry _ => counter_callback
    | OtherEntry => counter_fallback
    end.
Definition counter_calls := CallSemantics (λ f xs _, counter_choice f xs) counter_body.
Definition counter_api :=
  ExpressionRuntime (λ _, impossible_effect) (λ _ _, impossible_effect) (call counter_calls)
    100%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition counter_heap (_ : nat) := hook_graph HookInstalled.

Lemma counter_forward : unary_entry counter_calls (PythonFrame tt) (relay counter_calls).
Proof.
  intros f [|x [|y xs]] w Hsel.
  - simpl in Hsel. unfold counter_choice in Hsel. by case_match.
  - exists x. split; first done. intros out after.
    change ((if Nat.eqb x 3 then counter_callback else counter_fallback) w out after <->
      counter_body (if Nat.eqb x 3 then NativeEntry tt else OtherEntry) x [] w out after).
    by case_match.
  - done.
Qed.

Local Notation table := (Pools (Id := nat) [] []).
Local Notation machine := (expression_machine counter_api table [ObjectValue 3]).
Local Notation side := (expression_sequence counter_api table [ObjectValue 3]).
Local Notation start := (Evaluating [] [ReadLocal 0; InvokeObject 0]).
Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state nat nat)].

(* Link the cyclic call specification, discharge every non-frame
   destination, then transfer the proof to the code's operational
   execution starting from a freshly allocated object store. *)
Theorem counter_safe w :
  adequate (Λ := machine) NotStuck start (w,None)
    (λ r τ, ∃ out, r = tagged_exit ObjectValue out ∧ τ.2 = pending out ∧
      linked_exit counter_calls counter_heap 2 3 w out τ.1).
Proof.
  apply (linked_forward_safe counter_api 5 counter_calls tt counter_choice counter_heap
    (λ _ _ _, eq_refl) counter_forward eq_refl
    (λ _ _ _ _, ex_intro _ hook_object eq_refl) resources); try done.
  - intros γ δ k Hother. apply graph_preserving_body.
    + intros f xs initial _. destruct k as [[]|[]|]; first done.
      * exists (Returned 3), (S initial). by left.
      * by exists (Raised 7), initial.
    + intros f xs initial out after _ Hrun. split; first done.
      destruct k as [[]|[]|]; first done.
      * destruct Hrun as [[-> _]|[-> _]]; by exists hook_object.
      * destruct Hrun as [-> _]. by exists hook_object.
  - apply hook_closed.
  - by exists hook_subject.
  - by exists hook_object.
Qed.

Lemma counter_result w out after :
  linked_exit counter_calls counter_heap 2 3 w out after ->
  (out = Returned 3 ∧ after = S w) ∨ (out = Raised 7 ∧ after = S (S w)).
Proof. by intros [Hcall _]. Qed.

(* Both postconditions actually occur. The exception skips the return
   step and carries the updated counter and pending identity together. *)
Theorem counter_trace w out after :
  counter_callback w out after ->
  language.nsteps (Λ := machine) (match out with Returned _ => 3 | Raised _ => 2 end)
    ([start],(w,None)) [] ([Complete (tagged_exit ObjectValue out)],(after,pending out)).
Proof.
  intros Hrun.
  have Ha : instruction_effect counter_api table [ObjectValue 3] (InvokeObject 0)
      [ObjectValue 3] w (tagged_exit ObjectValue out) after.
  { change (lift_value ObjectValue counter_callback w (tagged_exit ObjectValue out) after).
    apply lift_value_exact. by exists out. }
  replace (match out with Returned _ => 3 | Raised _ => 2 end) with
    (S (S (match out with Returned _ => 1 | Raised _ => 0 end))) by (destruct out; reflexivity).
  apply (sequential_more side). do 2 eexists. split.
  { eapply InvokeStep with (out := Returned (ObjectValue 3)) (after := w). done. }
  apply (sequential_more side). do 2 eexists. split.
  { exact (InvokeStep _ _ _ _ _ _ _ _ _ Ha). }
  destruct out; last constructor.
  apply (sequential_more side). do 2 eexists. split; [apply ReturnStep|constructor].
Qed.

Example counter_returns_self w :
  language.nsteps (Λ := machine) 3 ([start],(w,None)) []
    ([Complete (Returned (ObjectValue 3))],(S w,None)).
Proof. by apply (counter_trace w (Returned 3)); left. Qed.

Example counter_raises w :
  language.nsteps (Λ := machine) 2 ([start],(w,None)) []
    ([Complete (Raised 7)],(S (S w),Some 7)).
Proof. by apply (counter_trace w (Raised 7)); right. Qed.
