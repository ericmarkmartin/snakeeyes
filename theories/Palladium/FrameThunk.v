From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionFrame FrameChecked.

(* A nullary frame performs a unary call. Both operands come from
   the rooted constants of its code object. *)
Definition thunk_body {Id} (code f x : Id) : expression_body string Id :=
  Body code [] (Pools [f;x] [])
    (Expr.Return (Expr.Call (Expr.Constant 0) [Expr.Constant 1])).

Definition thunk_code := [LoadConstant 0; LoadConstant 1; InvokeObject 1].

Lemma lower_thunk {Id} (code f x : Id) :
  lower_frame (thunk_body code f x) [] = Some thunk_code.
Proof. reflexivity. Qed.

Lemma check_thunk {Id} (code f x : Id) :
  check_frame (thunk_body code f x) 0 = true.
Proof. reflexivity. Qed.

Lemma thunk_execution {W Id} (api : expression_runtime W Id) code f x w out after :
  frame_execution (thunk_body code f x) api [] w out after <->
    call_object api f [x] w out after.
Proof.
  rewrite (frame_execution_source _ _ _ _ _ _ _ (lower_thunk code f x)).
  cbn [thunk_body body_statement evaluate_return evaluate evaluate_all followed].
  change (option_effect (ObjectValue <$> constants (body_pool (thunk_body code f x)) !! 0))
    with (succeed (W:=W) (E:=Id) (ObjectValue f)).
  change (option_effect (ObjectValue <$> constants (body_pool (thunk_body code f x)) !! 1))
    with (succeed (W:=W) (E:=Id) (ObjectValue x)).
  rewrite !observe_success.
  change (call_effect api (ObjectValue f) [ObjectValue x]) with (lift_value ObjectValue (call_object api f [x])).
  rewrite observe_lift. split.
  - intros ([v|e] & next & Hrun & Hpost); destruct out; simpl in Hpost;
      destruct Hpost as [Heq Hstate]; simplify_eq; done.
  - intros Hrun. exists out, after. split; first done. by destruct out.
Qed.
