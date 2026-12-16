From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Truth Attributes Interop NativeExamples.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine Normalize Flow FlowCheck Conditional
  ConditionalPlan SavedGlobalModel SavedGlobalProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The receiver at 2 implements __bool__ by reading a data descriptor
   and then returning its configured bit. __len__ is present but cannot
   be used in place of this method. The entry profile rejects receivers
   other than 2 before attempting dispatch. *)
Definition canonical_bit (b : bool) := if b then 18 else 17.
Definition read_bit x := if Nat.eqb x 17 then Some false else
  if Nat.eqb x 18 then Some true else None.
Lemma read_canonical b : read_bit (canonical_bit b) = Some b.
Proof. by destruct b. Qed.

Definition read_trigger (bit : bool) x :=
  chain (generic_get switch_attributes x 13) (λ _, succeed bit).
Definition lazy_truth (bit : bool) (x : nat) : effect binding_state bool nat :=
  if Nat.eqb x 2 then
    truth_call (ssize_max:=100%Z) (λ _ _, (Some tt, Some tt))
      (λ _, read_trigger bit) (λ _ _, impossible_effect) x
  else λ w r t, r = Raised 7 ∧ t = w.
Definition trigger_reply {A} (value : A) w : api_result A nat :=
  match w with PickAndRaise => Raised 7 | _ => Returned value end.

Lemma lazy_truth_at bit w :
  effect_at (lazy_truth bit 2) w (trigger_reply bit w) EchoInstalled.
Proof.
  have H : effect_at (read_trigger bit 2) w (trigger_reply bit w) EchoInstalled.
  { unfold read_trigger. pose proof (trigger_at w) as H. destruct w.
    - by eapply chain_success_at; first exact H.
    - eapply chain_error_at; exact H.
    - by eapply chain_success_at; first exact H. }
  intros r t. rewrite -H. split.
  - intros Hrun. unfold lazy_truth in Hrun. inversion Hrun; subst; done.
  - intros Hrun. by eapply TruthBool with (s:=tt).
Qed.

(* def outer(x, y):
       return target(x, x or target(y))
   def picker(a, b): return b
   def truth_service(x):
       ignored = x.trigger
       return configured_bit

   The same compiler and proof also cover "and". The outer target
   is captured before the test and the inner one is fetched after it. *)
Definition lazy_local (x : string) := Conditional.Strict (Expr.Local x).
Definition lazy_target : Conditional.term string := Conditional.Strict (Expr.Global 0).
Definition lazy_fallback := Conditional.Call lazy_target [lazy_local "y"].
Definition lazy_operand take :=
  Conditional.Guard take (lazy_local "x") lazy_fallback.
Definition lazy_expression take :=
  Conditional.Call lazy_target [lazy_local "x";lazy_operand take].
Definition lazy_outer_table := Pools [3] target_names.
Definition lazy_switch_table bit := Pools [canonical_bit bit] trigger_names.
Definition lazy_params := ["x";"y"].
Definition lazy_locals (x : string) : temporary string := inl x.

Definition lazy_bodies take bit key : Flow.routine (temporary string) nat :=
  match key with
  | Outer => generate_routine 0 9 lazy_params lazy_outer_table (lazy_expression take)
  | Switch => Flow.Routine 4 [lazy_locals "x"] (lazy_switch_table bit)
      (Flow.Save (lazy_locals "ignored")
        (Expr.GetAttr (Expr.Local (lazy_locals "x")) (Expr.NameLiteral 0))
        (Flow.Finish (Expr.Return (Expr.Constant 0))))
  | Pick => Flow.Routine 6 [lazy_locals "a";lazy_locals "b"] (Pools [] [])
      (Flow.Finish (Expr.Return (Expr.Local (lazy_locals "b"))))
  end.

Definition lazy_dispatch f (xs : list nat) (_ : binding_state)
    : destination global_frame callback :=
  match f, xs with
  | 10, [2;_] => PythonFrame Outer
  | 3, [2] => PythonFrame Switch
  | 5, [_;_] => PythonFrame Pick
  | 8, [_] => NativeEntry Echo
  | _, _ => OtherEntry
  end.

Definition saved_invoke i j := BindRoute [ReadLocal i;ReadLocal j;ReadLocal 0;InvokeObject 2]
  (ExitRoute [ReadLocal 0]).
Definition simple_arm := saved_invoke 2 1.
Definition other_arm := BindRoute [LoadNameLiteral 0;ResolveGlobal]
  (BindRoute [ReadLocal 5]
    (BindRoute [ReadLocal 1;ReadLocal 0;InvokeObject 1] (saved_invoke 5 4))).
Definition lazy_routes take := BindRoute [LoadNameLiteral 0;ResolveGlobal]
  (BindRoute [ReadLocal 1] (BindRoute [ReadLocal 2]
    (TestRoute [LoadConstant 0;ReadLocal 0;InvokeObject 1]
      (select_arm take other_arm simple_arm) (select_arm take simple_arm other_arm)))).

Lemma checked_lazy take bit :
  object_flow (lazy_bodies take bit Outer) 2 = Some (lazy_routes take).
Proof. by destruct take. Qed.

Lemma lazy_shape f xs w key :
  lazy_dispatch f xs w = PythonFrame key ->
    match key with
    | Outer => ∃ y, xs = [2;y]
    | Switch => xs = [2]
    | Pick => ∃ x y, xs = [x;y]
    end.
Proof.
  destruct f as [|[|[|[|[|[|[|[|[|[|[|f]]]]]]]]]]]; try done;
    destruct xs as [|x [|y [|z xs]]]; try done;
    try (destruct x as [|[|[|x]]]; try done); intros [= <-]; eauto.
Qed.

Lemma lazy_unary f xs w key :
  lazy_dispatch f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  destruct f as [|[|[|[|[|[|[|[|[|[|[|f]]]]]]]]]]]; try done;
    destruct xs as [|x [|y [|z xs]]]; try done;
    try (destruct x as [|[|[|x]]]; try done); eauto.
Qed.
