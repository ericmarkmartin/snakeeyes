From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionFrame.

(* Lexically scoped temporaries in evaluation order. A later binding
   may shadow an earlier name. Every slot lasts until the block exits,
   so rebinding does not claim to run a finalizer at that point. *)
Definition bindings (Name : Type) := list (Name * Expr.expression Name).

Record local_block (Name Id : Type) := Block {
  initializers : bindings Name;
  returning : expression_body Name Id
}.
Arguments Block {Name Id} _ _.
Arguments initializers {Name Id} _.
Arguments returning {Name Id} _.

Section Evaluation.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable mode : observation.
  Variable stmt : Expr.statement Name.

  Fixpoint evaluate_bindings (bs : bindings Name) locals w (post : expression_result Id -> W -> Prop) :=
    match bs with
    | [] => evaluate_return api table locals mode stmt w post
    | (name,e) :: rest => evaluate api table locals mode e w
        (λ v after, evaluate_bindings rest ((name,v) :: locals) after post)
        (λ err, post (Raised err))
    end.
End Evaluation.

Definition evaluate_block `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    (mode : observation) (b : local_block Name Id) xs :=
  let body := returning b in
  evaluate_bindings api (body_pool body) mode (body_statement body)
    (initializers b) (body_locals body xs).

(* The existing untyped expression instructions form each segment.
   Save the successful result of a nonfinal segment in local 0,
   shifting every earlier local by one. *)
Inductive segments :=
  | ReturnCode (code : list instruction)
  | SaveCode (code : list instruction) (rest : segments).

Definition segment_head program :=
  match program with ReturnCode code | SaveCode code _ => code end.
Definition following_segments program :=
  match program with ReturnCode _ => None | SaveCode _ rest => Some rest end.

Definition extend_layout {Name} (scope : layout Name) name :=
  Layout (name :: local_names scope) (constant_count scope) (name_count scope).

Section Lowering.
  Context `{EqDecision Name}.

  Fixpoint emit_bindings (bs : bindings Name) scope stmt : option segments :=
    match bs with
    | [] => ReturnCode <$> lower_return scope stmt
    | (name,e) :: rest =>
        emit_expression scope e ≫= λ code,
        SaveCode code <$> emit_bindings rest (extend_layout scope name) stmt
    end.

  Context {Id : Type}.
  Variable b : local_block Name Id.
  Local Notation body := (returning b).
  Local Notation table := (body_pool body).
  Local Notation params := (formals body).

  Definition emit_block argc :=
    if bool_decide (NoDup params ∧ argc = length params) then
      emit_bindings (initializers b) (body_layout body) (body_statement body)
    else None.

  Definition lower_block (xs : list Id) := emit_block (length xs).

  Theorem lower_block_iff xs program :
    lower_block xs = Some program <->
      NoDup params ∧ length xs = length params ∧
      (body_locals body xs).*2 = body_inputs xs ∧
      emit_bindings (initializers b) (frame_layout table (body_locals body xs))
        (body_statement body) = Some program.
  Proof.
    rewrite /lower_block /emit_block. case_bool_decide as H; last naive_solver.
    have Hargs : length (body_inputs xs) = length params by rewrite /body_inputs length_fmap; tauto.
    rewrite /frame_layout /body_locals fst_zip ?snd_zip; try lia. naive_solver.
  Qed.
End Lowering.

Lemma lower_single `{EqDecision Name} {Id} (body : expression_body Name Id) xs :
  lower_block (Block [] body) xs = ReturnCode <$> lower_frame body xs.
Proof.
  unfold lower_block, emit_block, lower_frame. cbn [returning initializers emit_bindings].
  case_bool_decide; case_decide; naive_solver.
Qed.
