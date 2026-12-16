From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  SortCheck.

(* These are operation inputs, not guessed results. Neither the value
   stored under a global name nor a receiver's class or method is
   decided by selecting the service. Nested calls go to the shared
   dispatcher with the usual evaluated argument list. *)
Inductive service_use (Id : Type) :=
  | GlobalRead (name : Id)
  | AttributeRead (receiver name : Id)
  | LengthRead (receiver : Id)
  | IntegerBuild (value : Z).
Arguments GlobalRead {Id} _.
Arguments AttributeRead {Id} _ _.
Arguments LengthRead {Id} _.
Arguments IntegerBuild {Id} _.
Global Instance service_use_eq_dec `{EqDecision Id} : EqDecision (service_use Id).
Proof. solve_decision. Defined.

Definition enable_service {W Id A} (allow : service_use Id -> bool) use
    (action : effect W A Id) :=
  if allow use then action else impossible_effect.

Definition restrict_runtime {W Id} (allow : service_use Id -> bool)
    (api : expression_runtime W Id) :=
  ExpressionRuntime
    (λ key, enable_service allow (GlobalRead key) (resolve_global api key))
    (λ x key, enable_service allow (AttributeRead x key) (lookup_field api x key))
    (call_object api) (scalar_bound api)
    (λ x, enable_service allow (LengthRead x) (raw_length api x))
    (λ z, enable_service allow (IntegerBuild z) (wrap_integer api z)).

(* Known inputs need not be literals. Locals receive their actual
   identities at frame entry. Unknown means an arbitrary result of
   an effect, even if it came from an earlier read of the same name. *)
Definition service_output {Id} (table : pools Id) (inputs : list (datum Id)) op : option (datum Id) :=
  match op with
  | ReadLocal i => inputs !! i
  | LoadConstant i => ObjectValue <$> constants table !! i
  | LoadNameLiteral i => ObjectValue <$> name_ids (name_literals table) !! i
  | LoadScalar z => Some (ScalarValue z)
  | _ => None
  end.

Definition service_input {Id} op (known : list (option (datum Id))) :
    option (list (service_use Id)) :=
  match op, known with
  | ResolveGlobal, Some (ObjectValue name) :: _ => Some [GlobalRead name]
  | LookupAttribute, Some (ObjectValue name) :: Some (ObjectValue x) :: _ =>
      Some [AttributeRead x name]
  | MeasureLength, Some (ObjectValue x) :: _ => Some [LengthRead x]
  | MakeInteger, Some (ScalarValue z) :: _ => Some [IntegerBuild z]
  | (ReadLocal _ | LoadConstant _ | LoadNameLiteral _ | LoadScalar _ | InvokeObject _), _ =>
      Some []
  | _, _ => None
  end.

Section Scan.
  Context {Id : Type}.
  Variable table : pools Id.
  Variable inputs : list (datum Id).

  Definition updated_inputs op (known : list (option (datum Id))) :=
    service_output table inputs op :: drop (arity op) known.

  Fixpoint service_scan code known :=
    match code with
    | [] => Some []
    | op::rest =>
        service_input op known ≫= λ here,
        service_scan rest (updated_inputs op known) ≫= λ later,
        Some (here ++ later)
    end.

  Lemma service_scan_cons op rest known uses :
    service_scan (op::rest) known = Some uses <->
    ∃ here later, service_input op known = Some here ∧
      service_scan rest (updated_inputs op known) = Some later ∧ uses = here ++ later.
  Proof.
    cbn [service_scan]. destruct (service_input op known), (service_scan rest _);
      cbn [mbind option_bind]; naive_solver.
  Qed.
End Scan.

(* Declining a plan has two possible causes. The expression failed
   the structural checks, or the operands require a dynamic service
   proof beyond the finite list this analysis provides. *)
Definition service_plan `{EqDecision Name} {Id} (body : expression_body Name Id) xs :=
  analyze_frame body (length xs) ≫= λ code,
  service_scan (body_pool body) (body_inputs xs) code [] ≫= λ uses,
  Some (code,uses).

Lemma service_plan_iff `{EqDecision Name} {Id} (body : expression_body Name Id) xs code uses :
  service_plan body xs = Some (code,uses) <->
  analyze_frame body (length xs) = Some code ∧
  service_scan (body_pool body) (body_inputs xs) code [] = Some uses.
Proof.
  unfold service_plan. destruct (analyze_frame _ _) as [body_code|]; last naive_solver.
  cbn [mbind option_bind]. split.
  - destruct (service_scan _ _ body_code []) eqn:Hs; last done. by intros [= <- <-].
  - intros [[= <-] Huses]. by rewrite Huses.
Qed.
