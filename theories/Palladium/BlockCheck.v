From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower ExpressionFrame
  OperandSort SortCheck Block.

Definition save_sort scope s :=
  SortLayout (s :: input_sorts scope) (constant_slots scope) (name_slots scope).

Fixpoint check_segments scope program :=
  match program with
  | ReturnCode code => check_result scope code
  | SaveCode code rest =>
      check_result scope code ≫= λ s, check_segments (save_sort scope s) rest
  end.

Section Check.
  Context `{EqDecision Name} {Id : Type}.
  Variable b : local_block Name Id.
  Local Notation table := (body_pool (returning b)).

  (* Internal blocks can return scalars or objects. An object call
     additionally checks its final representation, exactly once. *)
  Definition analyze_block argc :=
    let scope := SortLayout (replicate argc RefSort)
      (length (constants table)) (length (name_literals table)) in
    emit_block b argc ≫= λ program,
      (λ s, (s,program)) <$> check_segments scope program.

  Definition object_block argc :=
    match analyze_block argc with
    | Some (RefSort,program) => Some program
    | _ => None
    end.

  Lemma analyze_block_iff xs s program :
    analyze_block (length xs) = Some (s,program) <->
      lower_block b xs = Some program ∧
      check_segments (runtime_layout table (body_inputs xs)) program = Some s.
  Proof.
    rewrite /analyze_block /lower_block /runtime_layout body_input_sorts.
    rewrite bind_Some. split.
    - intros (code & Hcode & Hs). apply fmap_Some in Hs as (k & Hs & [= <- <-]). done.
    - intros [Hcode Hs]. exists program. split; first done. by rewrite Hs.
  Qed.

  Lemma object_block_iff xs program :
    object_block (length xs) = Some program <->
      lower_block b xs = Some program ∧
      check_segments (runtime_layout table (body_inputs xs)) program = Some RefSort.
  Proof.
    rewrite -analyze_block_iff /object_block.
    destruct (analyze_block _) as [[[|] code]|]; naive_solver.
  Qed.
End Check.

(* The block checker conservatively extends the one-expression checker. *)
Theorem object_single `{EqDecision Name} {Id} (body : expression_body Name Id) argc :
  object_block (Block [] body) argc = ReturnCode <$> analyze_frame body argc.
Proof.
  unfold object_block, analyze_block, emit_block, analyze_frame.
  cbn [returning initializers emit_bindings]. case_bool_decide; last done.
  destruct (lower_return _ _) as [code|]; last done.
  cbn [fmap option_fmap option_map mbind option_bind check_segments].
  by destruct (check_result _ _) as [[]|].
Qed.
