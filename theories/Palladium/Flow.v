From Stdlib Require Import Lia ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionFrame Block.

(* Straight-line expressions remain the unit of evaluation. A decision
   consumes a scalar or a *known* Boolean identity. An arbitrary object
   needs a truth operation first, which can be a call on the same stack. *)
Definition branch_bit {Id} (boolean : Id -> option bool) (v : datum Id) :=
  match v with
  | ObjectValue x => boolean x
  | ScalarValue n => Some (negb (Z.eqb n 0))
  end.

Definition select_arm {A : Type} (b : bool) (yes no : A) := if b then yes else no.

Module Flow.
  Inductive script (Name : Type) :=
    | Finish (statement : Expr.statement Name)
    | Save (name : Name) (rhs : Expr.expression Name) (next : script Name)
    | Decide (test : Expr.expression Name) (yes no : script Name).
  Arguments Finish {Name} _.
  Arguments Save {Name} _ _ _.
  Arguments Decide {Name} _ _ _.

  Record routine (Name Id : Type) := Routine {
    identity : Id;
    parameters : list Name;
    table : pools Id;
    entry : script Name
  }.
  Arguments Routine {Name Id} _ _ _ _.
  Arguments identity {Name Id} _.
  Arguments parameters {Name Id} _.
  Arguments table {Name Id} _.
  Arguments entry {Name Id} _.

  Definition first {Name} (path : script Name) :=
    match path with
    | Finish statement => statement
    | Save _ e _ | Decide e _ _ => Expr.Return e
    end.

  (* Use the ordinary code identity, argument convention and root set
     for the whole activation. The first expression runs in that scope. *)
  Definition header {Name Id} (b : routine Name Id) :=
    Body (identity b) (parameters b) (table b) (first (entry b)).

  Fixpoint from_bindings {Name} (bs : bindings Name) (tail : script Name) :=
    match bs with
    | [] => tail
    | (x,e) :: rest => Save x e (from_bindings rest tail)
    end.
  Definition from_block {Name Id} (b : local_block Name Id) :=
    let body := returning b in
    Routine (code_identity body) (formals body) (body_pool body)
      (from_bindings (initializers b) (Finish (body_statement body))).
End Flow.

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable table : pools Id.
  Variable mode : observation.
  Local Notation failed post := (λ e, post (Raised e)).

  Fixpoint evaluate_flow (path : Flow.script Name) locals w (post : expression_result Id -> W -> Prop) :=
    match path with
    | Flow.Finish stmt => evaluate_return api table locals mode stmt w post
    | Flow.Save x e next => evaluate api table locals mode e w
        (λ v t, evaluate_flow next ((x,v) :: locals) t post) (failed post)
    | Flow.Decide test yes no => evaluate api table locals mode test w
        (λ v t, match branch_bit boolean v with
                | Some true => evaluate_flow yes locals t post
                | Some false => evaluate_flow no locals t post
                | None => False
                end) (failed post)
    end.
End Source.

Definition evaluate_routine `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    boolean mode (b : Flow.routine Name Id) xs :=
  evaluate_flow api boolean (Flow.table b) mode (Flow.entry b) (body_locals (Flow.header b) xs).

(* Target branches are finite code, with no Gallina continuations. *)
Inductive routes :=
  | ExitRoute (code : list instruction)
  | BindRoute (code : list instruction) (next : routes)
  | TestRoute (code : list instruction) (yes no : routes).
Definition route_head path :=
  match path with ExitRoute c | BindRoute c _ | TestRoute c _ _ => c end.

Section Compiler.
  Context `{EqDecision Name}.
  Fixpoint emit_flow scope (path : Flow.script Name) : option routes :=
    match path with
    | Flow.Finish stmt => ExitRoute <$> lower_return scope stmt
    | Flow.Save x e next =>
        emit_expression scope e ≫= λ c,
        BindRoute c <$> emit_flow (extend_layout scope x) next
    | Flow.Decide test yes no =>
        emit_expression scope test ≫= λ c,
        emit_flow scope yes ≫= λ p,
        TestRoute c p <$> emit_flow scope no
    end.

  Context {Id : Type}.
  Variable b : Flow.routine Name Id.
  Local Notation header := (Flow.header b).
  Local Notation args := (Flow.parameters b).
  Definition emit_routine argc :=
    if bool_decide (NoDup args ∧ argc = length args)
    then emit_flow (body_layout header) (Flow.entry b)
    else None.
  Definition lower_routine (xs : list Id) := emit_routine (length xs).

  Lemma lower_routine_iff xs program :
    lower_routine xs = Some program <->
      NoDup args ∧ length xs = length args ∧
      (body_locals header xs).*2 = body_inputs xs ∧
      emit_flow (frame_layout (Flow.table b) (body_locals header xs)) (Flow.entry b) = Some program.
  Proof.
    rewrite /lower_routine /emit_routine. case_bool_decide as H; last naive_solver.
    have Hargs : length (body_inputs xs) = length args by rewrite /body_inputs length_fmap; tauto.
    rewrite /frame_layout /body_locals. cbn [Flow.header formals].
    rewrite fst_zip ?snd_zip; try lia. naive_solver.
  Qed.
End Compiler.
