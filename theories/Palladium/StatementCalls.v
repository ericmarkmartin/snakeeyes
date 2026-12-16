From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionEffects
  ExpressionFrame ExpressionCalls ExpressionExact WithSource StatementSlots Statements StatementTrace.

(* The local lookup on both sides is the same program evaluation.
   A caller can reuse an existing relation for a single invocation
   even when the callee may produce several successor worlds. *)
Section Operations.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable s : handler_stack Id.
  Variable names : list Name.
  Variable xs : list Id.
  Local Notation locals := (zip names (body_inputs xs)).
  Local Notation operation := (statement_expression (api s) table names).
  Local Notation sem := (evaluate_statement api model table s names).

  Lemma loaded_local name v w :
    fetch name locals = Some (ObjectValue v) ->
    effect_at (operation (Expr.Return (Expr.Local name)) xs) w (Returned v) w.
  Proof. intros Hx. apply object_expression_at. by apply exact_local. Qed.

  Lemma invoking_local fn arg f x w out u :
    fetch fn locals = Some (ObjectValue f) ->
    fetch arg locals = Some (ObjectValue x) ->
    operation (return_call fn arg) xs w out u <-> call_object (api s) f [x] w out u.
  Proof.
    intros Hfn Harg. unfold statement_expression, object_expression.
    rewrite (evaluate_local_call _ _ _ _ _ f x Hfn Harg).
    split.
    - intros ([a|e] & next & Hstep & Hpost); destruct out; simpl in Hpost;
        destruct Hpost as [Heq Hstate]; simplify_eq; done.
    - intros Hrun. exists out,u. split; first done. by destruct out.
  Qed.

  Theorem returning_local_call fn arg f x w r u :
    fetch fn locals = Some (ObjectValue f) ->
    fetch arg locals = Some (ObjectValue x) ->
    sem (Stmt.End (return_call fn arg)) xs w r u <->
      r.1 = xs ∧ call_object (api s) f [x] w r.2 u.
  Proof.
    intros Hfn Harg. by rewrite -(invoking_local _ _ _ _ _ _ _ Hfn Harg).
  Qed.
End Operations.
