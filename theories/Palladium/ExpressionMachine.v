From Stdlib Require Import ZArith Lia.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects CodeNames.
From SnakeEyes.Palladium Require Import Language Lockstep Expression.

(* Postfix instructions. Each completed subexpression leaves exactly
   one temporary. The next operation uses the top n temporaries in
   source order, replacing them with its result. *)
Inductive instruction :=
  | ReadLocal (i : nat)
  | LoadConstant (i : nat)
  | LoadNameLiteral (i : nat)
  | ResolveGlobal
  | LookupAttribute
  | InvokeObject (argc : nat)
  | LoadScalar (z : Z)
  | MeasureLength
  | MakeInteger.

Definition arity (op : instruction) : nat :=
  match op with
  | ReadLocal _ | LoadConstant _ | LoadNameLiteral _ | LoadScalar _ => 0
  | ResolveGlobal | MeasureLength | MakeInteger => 1
  | LookupAttribute => 2
  | InvokeObject argc => S argc
  end.

Section Action.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Implicit Types stack args : list (datum Id).

  Definition perform (op : instruction) args : effect W (datum Id) Id :=
    match op, args with
    | ReadLocal i, [] => option_effect (inputs !! i)
    | LoadConstant i, [] => option_effect (ObjectValue <$> constants table !! i)
    | LoadNameLiteral i, [] => option_effect (ObjectValue <$> name_ids (name_literals table) !! i)
    | ResolveGlobal, [k] => global_effect api k
    | LookupAttribute, [v;k] => attribute_effect api v k
    | InvokeObject _, f :: vs => call_effect api f vs
    | LoadScalar z, [] => succeed (ScalarValue z)
    | MeasureLength, [v] => measure_effect api v
    | MakeInteger, [n] => wrap_effect api n
    | _, _ => impossible_effect
    end.

  Definition instruction_effect op stack :=
    if decide (arity op <= length stack) then perform op (rev (take (arity op) stack))
    else impossible_effect.

  Lemma instruction_inputs op args stack :
    arity op = length args ->
    instruction_effect op (rev args ++ stack) = perform op args ∧
    drop (arity op) (rev args ++ stack) = stack.
  Proof.
    intros H. have Hlen : arity op = length (rev args) by rewrite length_rev.
    rewrite /instruction_effect Hlen decide_True; last by rewrite length_app; lia.
    by rewrite take_app_length drop_app_length rev_involutive.
  Qed.
End Action.

Inductive expression_process (Id : Type) :=
  | Evaluating (stack : list (datum Id)) (body : list instruction)
  | Complete (out : expression_result Id).
Arguments Evaluating {Id} _ _.
Arguments Complete {Id} _.

Definition expression_value {Id} (p : expression_process Id) :=
  match p with Complete r => Some r | _ => None end.

Definition expression_next {Id} stack op body (out : expression_result Id) :=
  match out with
  | Returned v => Evaluating (v :: drop (arity op) stack) body
  | Raised e => Complete (Raised e)
  end.

Section Machine.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation term := (expression_process Id).
  Local Notation state := (machine_state W Id).
  Local Notation action := (instruction_effect api table inputs).

  (* A primitive can mutate the world and then raise. A raised
     exception immediately abandons all remaining instructions. *)
  Inductive expression_step : term -> state -> term -> state -> Prop :=
    | InvokeStep stack op body w out after :
        action op stack w out after ->
        expression_step (Evaluating stack (op :: body)) (w,None)
          (expression_next stack op body out) (after,pending out)
    | ReturnStep v w :
        expression_step (Evaluating [v] []) (w,None) (Complete (Returned v)) (w,None).

  Lemma expression_laws : LanguageMixin Complete expression_value (quiet expression_step).
  Proof.
    constructor; first done.
    - intros [stack body|r] v Hv; [done|by injection Hv as ->].
    - intros p σ κ q τ forks (_ & _ & Hmove). by destruct Hmove.
  Qed.

  Definition expression_sequence := Sequential Complete expression_value
    expression_step expression_laws.
  Definition expression_machine := sequential_language expression_sequence.

  Lemma invoke_step stack op body w q τ :
    expression_step (Evaluating stack (op :: body)) (w,None) q τ <->
    ∃ out after, action op stack w out after ∧ q = expression_next stack op body out ∧
      τ = (after,pending out).
  Proof.
    split; first by inversion 1; subst; do 2 eexists.
    intros (out & after & Ha & -> & ->). by constructor.
  Qed.
End Machine.
