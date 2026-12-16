From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine.

(* A coarse distinction sufficient for the untyped operand stack.
   Object identities include Python ints, even when their numeric
   payload also admits an unboxed machine representation. *)
Inductive operand_sort := RefSort | ScalarSort.
Global Instance operand_sort_eq_dec : EqDecision operand_sort.
Proof. solve_decision. Defined.

Definition sort_of {Id} (v : datum Id) :=
  match v with ObjectValue _ => RefSort | ScalarValue _ => ScalarSort end.

Record sort_layout := SortLayout {
  input_sorts : list operand_sort;
  constant_slots : nat;
  name_slots : nat
}.

Definition runtime_layout {Id} (table : pools Id) (inputs : list (datum Id)) :=
  SortLayout (sort_of <$> inputs) (length (constants table)) (length (name_literals table)).

(* Inputs are in expression order. The machine keeps them reversed.
   ResolveGlobal and LookupAttribute consume a name object. Whether
   the object is a valid name is a runtime contract question. *)
Definition expects op :=
  match op with
  | ResolveGlobal | MeasureLength => [RefSort]
  | LookupAttribute => [RefSort;RefSort]
  | InvokeObject n => replicate (S n) RefSort
  | MakeInteger => [ScalarSort]
  | _ => []
  end.

Lemma expects_arity op : length (expects op) = arity op.
Proof. destruct op; try done. by apply length_replicate. Qed.

Section Validation.
  Variable scope : sort_layout.

  Definition produces op :=
    match op with
    | ReadLocal i => input_sorts scope !! i
    | LoadConstant i => if Nat.ltb i (constant_slots scope) then Some RefSort else None
    | LoadNameLiteral i => if Nat.ltb i (name_slots scope) then Some RefSort else None
    | LoadScalar _ | MeasureLength => Some ScalarSort
    | ResolveGlobal | LookupAttribute | InvokeObject _ | MakeInteger => Some RefSort
    end.

  Definition inspect_op op stack :=
    if bool_decide (rev (take (arity op) stack) = expects op) then
      (λ result, result :: drop (arity op) stack) <$> produces op
    else None.

  Fixpoint inspect_code code stack : option (list operand_sort) :=
    match code with
    | [] => Some stack
    | op::rest => inspect_op op stack ≫= inspect_code rest
    end.

  Definition check_result code :=
    match inspect_code code [] with Some [s] => Some s | _ => None end.

  Lemma inspected op stack next :
    inspect_op op stack = Some next <->
    rev (take (arity op) stack) = expects op ∧
      ∃ s, produces op = Some s ∧ next = s :: drop (arity op) stack.
  Proof.
    unfold inspect_op. case_bool_decide; last naive_solver.
    by rewrite fmap_Some; naive_solver.
  Qed.

  Lemma inspect_push op args stack :
    length args = arity op ->
    inspect_op op (rev args ++ stack) =
      if bool_decide (args = expects op)
      then (λ s, s :: stack) <$> produces op
      else None.
  Proof.
    intros H. have Hlen : length (rev args) = arity op by rewrite length_rev.
    by rewrite /inspect_op -Hlen take_app_length drop_app_length rev_involutive.
  Qed.

  Lemma inspect_append code suffix stack :
    inspect_code (code ++ suffix) stack =
    inspect_code code stack ≫= inspect_code suffix.
  Proof.
    induction code as [|op code IH] in stack |- *; first done.
    cbn [app inspect_code]. destruct (inspect_op op stack) as [s|]; last done.
    apply IH.
  Qed.

  Lemma check_result_iff code s :
    check_result code = Some s <-> inspect_code code [] = Some [s].
  Proof.
    unfold check_result. destruct (inspect_code code []) as [[|k [|t rest]]|]; naive_solver.
  Qed.
End Validation.
