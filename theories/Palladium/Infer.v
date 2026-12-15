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

(* A reader may analyze several alternatives. Each alternative runs
   the rest of the program with its own payload, slot and result
   facts. Only the exit reports need to be joined. *)
Definition read_step := facts -> (facts -> report -> option report) -> option report.

Definition one_read (read : facts -> option (facts * report)) : read_step :=
  λ info visit,
    match read info with
    | Some (changed,measured) => visit changed measured
    | None => None
    end.

Definition continue_read measured (visit : interval -> option report) :=
  match success measured with
  | Some r => add_error (exceptional measured) <$> visit r
  | None => Some measured
  end.

(* An uncaught exception skips the continuation. A possibly failing
   callback joins the exception with the continuation's effects. *)
Section Analysis.
  Variable mode : precision.
  Variable family : array_kind.
  Variable read : read_step.

  Fixpoint infer_paths info (rs : list interval) (body : code hook) : option report :=
    match body with
    | Copy _ next => infer_paths info rs next
    | Call f _ next =>
        if always_aborts f then Some only_error
        else if allowed family f then
          add_error (may_raise f) <$> infer_paths (update_facts mode f info) rs next
        else None
    | ReturnLength _ => read info (λ _ m, Some m)
    | ReturnConstant z => Some (single_value z)
    | BindLength _ next =>
        read info (λ changed measured,
          continue_read measured (λ r, infer_paths changed (r::rs) next))
    | IfZero i yes no =>
        match rs !! i with
        | Some r => choose r (infer_paths info rs yes) (infer_paths info rs no)
        | None => None
        end
    | ReturnScalar i => succeeds <$> rs !! i
    | BindItem _ _ _ | TryCall _ _ _ _ | RaiseLocal _ => None
    end.

  (* Scope is checked independently, including both sides of a
     conditional. This pass starts with a single object and no scalars. *)
  Definition analyze_paths info body :=
    if check_scope 1 0 body then infer_paths info [] body else None.

  Definition named_paths {Name} `{EqDecision Name} (x : Name) info body :=
    match lower [x] [] body with
    | Some c => analyze_paths info c
    | None => None
    end.

End Analysis.

Definition infer_with mode family read := infer_paths mode family (one_read read).
Definition analyze_with mode family read := analyze_paths mode family (one_read read).
Definition named_with {Name} `{EqDecision Name} mode family read :=
  named_paths (Name := Name) mode family (one_read read).

Definition primitive_read limit info := Some (info,measure limit info).

Section Primitive.
  Variable mode : precision.
  Variable limit : Z.
  Variable family : array_kind.

  Definition infer := infer_with mode family (primitive_read limit).
  Definition analyze := analyze_with mode family (primitive_read limit).
  Definition analyze_named {Name} `{EqDecision Name} :=
    named_with (Name := Name) mode family (primitive_read limit).

  Definition check_value {Name} `{EqDecision Name} (x : Name) info body expected :=
    match analyze_named x info body with
    | Some r => proves_value r expected
    | None => false
    end.
End Primitive.
