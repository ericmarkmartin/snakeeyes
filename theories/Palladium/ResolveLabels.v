From iris.program_logic Require Import language.
From SnakeEyes.Palladium Require Import Language Scope.

(* Resolve a callback to a specification label for static checking.
   The operational program keeps its original labels. *)
Fixpoint resolve_code {F G} (select : G -> F) (body : code G) : code F :=
  match body with
  | Copy i next => Copy i (resolve_code select next)
  | Call f i next => Call (select f) i (resolve_code select next)
  | ReturnLength i => ReturnLength i
  | ReturnConstant z => ReturnConstant z
  | BindLength i next => BindLength i (resolve_code select next)
  | IfZero i yes no => IfZero i (resolve_code select yes) (resolve_code select no)
  | ReturnScalar i => ReturnScalar i
  | BindItem i n next => BindItem i n (resolve_code select next)
  | TryCall f i yes no => TryCall (select f) i (resolve_code select yes) (resolve_code select no)
  | RaiseLocal i => RaiseLocal i
  end.

Lemma resolve_identity {F} (body : code F) : resolve_code id body = body.
Proof. induction body; simpl; congruence. Qed.

Lemma resolve_scope {F G} (select : G -> F) body locals registers :
  check_scope locals registers (resolve_code select body) = check_scope locals registers body.
Proof.
  induction body in locals, registers |- *; simpl;
    by rewrite ?IHbody ?IHbody1 ?IHbody2.
Qed.
