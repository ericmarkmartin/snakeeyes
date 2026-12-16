From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CodeNames.
From SnakeEyes.Palladium Require Import Lowering Expression ExpressionMachine.

(* The only environment used while compiling consists of local names
   and two table sizes. Neither a callable identity nor an integer
   payload gets embedded by looking up a global at compile time. *)
Record layout (Name : Type) := Layout {
  local_names : list Name;
  constant_count : nat;
  name_count : nat
}.
Arguments Layout {Name} _ _ _.
Arguments local_names {Name} _.
Arguments constant_count {Name} _.
Arguments name_count {Name} _.

Definition frame_layout {Name Id} (table : pools Id) (locals : list (Name * datum Id)) :=
  Layout locals.*1 (length (constants table)) (length (name_literals table)).

Definition join_code (a b : option (list instruction)) :=
  match a, b with
  | Some first, Some second => Some (first ++ second)
  | _, _ => None
  end.

Fixpoint emit_each {A} (emit : A -> option (list instruction)) (args : list A) :=
  match args with
  | [] => Some []
  | x :: rest => join_code (emit x) (emit_each emit rest)
  end.

Section Lower.
  Context `{EqDecision Name}.
  Variable scope : layout Name.

  Fixpoint emit_expression (e : Expr.expression Name) : option (list instruction) :=
    match e with
    | Expr.Local name => (λ i, [ReadLocal i]) <$> resolve name (local_names scope)
    | Expr.Constant i => if Nat.ltb i (constant_count scope) then Some [LoadConstant i] else None
    | Expr.NameLiteral i => if Nat.ltb i (name_count scope) then Some [LoadNameLiteral i] else None
    | Expr.Global i =>
        if Nat.ltb i (name_count scope) then Some [LoadNameLiteral i;ResolveGlobal] else None
    | Expr.GetAttr receiver name =>
        join_code (emit_expression receiver)
          (join_code (emit_expression name) (Some [LookupAttribute]))
    | Expr.Call callee args =>
        join_code (emit_expression callee)
          (join_code (emit_each emit_expression args) (Some [InvokeObject (length args)]))
    | Expr.Scalar z => Some [LoadScalar z]
    | Expr.RawLength x => join_code (emit_expression x) (Some [MeasureLength])
    | Expr.BoxInteger x => join_code (emit_expression x) (Some [MakeInteger])
    end.

  Definition lower_return (s : Expr.statement Name) :=
    match s with Expr.Return e => emit_expression e end.
End Lower.

Lemma join_code_result a b code :
  join_code a b = Some code <->
  ∃ xs ys, a = Some xs ∧ b = Some ys ∧ code = xs ++ ys.
Proof.
  destruct a as [xs|], b as [ys|]; simpl; split; try discriminate;
    try by intros (? & ? & ? & ? & ?); naive_solver.
  intros [= <-]. by exists xs, ys.
Qed.
