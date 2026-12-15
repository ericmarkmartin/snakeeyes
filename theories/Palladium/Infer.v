From Stdlib Require Import Bool ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Language Sequences Scope Named Lowering Analysis.

Inductive zero_cases := ZeroOnly | NonzeroOnly | EitherCase.

Definition classify r :=
  if Z.eqb (lower_bound r) 0 && Z.eqb (upper_bound r) 0 then ZeroOnly
  else if Z.ltb (upper_bound r) 0 || Z.ltb 0 (lower_bound r)
       then NonzeroOnly else EitherCase.

Lemma classify_sound r z :
  contains r z ->
  match classify r with
  | ZeroOnly => z = 0%Z
  | NonzeroOnly => z ≠ 0%Z
  | EitherCase => True
  end.
Proof.
  unfold contains, classify. intros Hz. destruct (_ && _)%bool eqn:Heq.
  - rewrite andb_true_iff !Z.eqb_eq in Heq. lia.
  - destruct (_ || _)%bool eqn:Hlt; last done.
    rewrite orb_true_iff !Z.ltb_lt in Hlt. lia.
Qed.

Definition choose test (yes no : option report) :=
  match classify test with
  | ZeroOnly => yes
  | NonzeroOnly => no
  | EitherCase =>
      match yes, no with
      | Some a, Some b => Some (join_report a b)
      | _, _ => None
      end
  end.

Definition always_aborts f := match f with AbortCall => true | _ => false end.

(* An uncaught exception skips the continuation. A possibly failing
   callback joins the exception with the continuation's effects. *)
Section Analysis.
  Variable mode : precision.
  Variable limit : Z.
  Variable family : array_kind.

  Fixpoint infer info (rs : list interval) (body : code hook) : option report :=
    match body with
    | Copy _ next => infer info rs next
    | Call f _ next =>
        if always_aborts f then Some only_error
        else if allowed family f then
          add_error (may_raise f) <$> infer (update_facts mode f info) rs next
        else None
    | ReturnLength _ => Some (measure limit info)
    | ReturnConstant z => Some (single_value z)
    | BindLength _ next =>
        let measured := measure limit info in
        match success measured with
        | Some r => add_error (exceptional measured) <$> infer info (r::rs) next
        | None => Some measured
        end
    | IfZero i yes no =>
        match rs !! i with
        | Some r => choose r (infer info rs yes) (infer info rs no)
        | None => None
        end
    | ReturnScalar i => succeeds <$> rs !! i
    | BindItem _ _ _ | TryCall _ _ _ _ | RaiseLocal _ => None
    end.

  (* Scope is checked independently, including both sides of a
     conditional. This pass starts with a single object and no scalars. *)
  Definition analyze info body :=
    if check_scope 1 0 body then infer info [] body else None.

  Definition analyze_named {Name} `{EqDecision Name} (x : Name) info body :=
    match lower [x] [] body with
    | Some c => analyze info c
    | None => None
    end.

  Definition check_value {Name} `{EqDecision Name} (x : Name) info body expected :=
    match analyze_named x info body with
    | Some r => proves_value r expected
    | None => false
    end.
End Analysis.
