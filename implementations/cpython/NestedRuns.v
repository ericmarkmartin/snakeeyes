From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Palladium Require Import FrameControl StackProgram NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection.
From SnakeEyes.CPython Require Import NestedStack.

Local Open Scope nat_scope.

(* Each relay pays the cost of its live native frames. A missing
   leaf adds one more relay. Python forwarding frames do not allocate
   Caesium stack slots. *)
Definition call_space cost depth (fails : bool) :=
  cost * (if fails then S (S depth) else S depth).

Section Runs.
  Context {B : Type}.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable imports : chain_services.
  Variable reject : chain_fallback.
  Variable log : list nat.
  Local Notation m := (stack_semantics (open_chain_with depth fails ptr syms imports reject)).
  Local Notation api := (extended_api (Aux:=list nat) nested_api).
  Local Notation native := (native_chain_with ptr syms imports reject).
  Local Notation w := (tt,log).
  Variable active : state -> B -> Prop.
  Variable enough : state -> nat -> Prop.
  Variable post : B -> state -> Prop.

  Definition run_below f xs k :=
    ∀ σ saved, active σ saved -> enough σ k ->
    ∃ τ, call m f xs (w,σ) (nested_result fails) (w,τ) ∧ post saved τ.

  Lemma redirect_below f xs g ys k :
    (∀ σ r τ, call m f xs σ r τ <-> call m g ys σ r τ) ->
    run_below g ys k -> run_below f xs k.
  Proof.
    intros Hsub Hrun σ saved Hstack Hspace.
    destruct (Hrun σ saved Hstack Hspace) as (τ & Hr & Hpost).
    exists τ. by rewrite Hsub.
  Qed.

  Variable cost : nat.
  Hypothesis relay : ∀ x k, run_below x [] k -> run_below 10 [x] (cost + k).
  Hypothesis echo : fails = false -> run_below 15 [11] 0.
  Hypothesis missing : fails = true -> run_below 8 [] 0.

  Local Definition remaining i := cost * (if fails then S i else i).

  Lemma run_last f (H : fails = f) :
    run_below (next_method f 0).1 [(next_method f 0).2] (cost * (if f then 1 else 0)).
  Proof.
    destruct f.
    - rewrite Nat.mul_1_r -[cost]Nat.add_0_r. exact (relay 8 0 (missing H)).
    - rewrite Nat.mul_0_r. by apply echo.
  Qed.

  Lemma run_thunk i : i ≤ depth -> run_below (thunk_id i) [] (remaining i).
  Proof.
    induction i as [|i IH]; intros Hi.
    - exact (redirect_below _ _ _ _ _ (λ σ r τ, nested_thunk depth fails api native 0 σ r τ Hi)
        (run_last fails eq_refl)).
    - have -> : remaining (S i) = cost + remaining i.
      { unfold remaining. destruct fails; rewrite Nat.mul_succ_r; lia. }
      exact (redirect_below _ _ _ _ _
        (λ σ r τ, nested_thunk depth fails api native (S i) σ r τ Hi)
        (relay _ _ (IH ltac:(lia)))).
  Qed.

  Theorem run_chain : run_below 13 [10;thunk_id depth] (call_space cost depth fails).
  Proof.
    have -> : call_space cost depth fails = cost + remaining depth.
    { unfold call_space, remaining. destruct fails; rewrite Nat.mul_succ_r; lia. }
    exact (redirect_below _ _ _ _ _ (nested_outer depth fails api native)
      (relay _ _ (run_thunk depth (Nat.le_refl depth)))).
  Qed.
End Runs.
