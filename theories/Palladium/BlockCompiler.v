From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionLower
  ExpressionCompiler ExpressionFrame Block.

Section Execution.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable mode : observation.

  Fixpoint run_segments program inputs w (post : expression_result Id -> W -> Prop) :=
    match program with
    | ReturnCode code => stack_return api table inputs mode code [] w post
    | SaveCode code rest => stack_return api table inputs mode code [] w
        (λ out, match out with
                | Returned v => λ after, run_segments rest (v :: inputs) after post
                | Raised e => post (Raised e)
                end)
    end.

  (* The induction hypothesis is used in the continuation, with
     the new world and actual value, including scalar intermediates.
     An escaping error bypasses this continuation entirely. *)
  Context `{EqDecision Name}.
  Variable stmt : Expr.statement Name.
  Theorem emit_bindings_correct bs locals program w post :
    emit_bindings bs (frame_layout table locals) stmt = Some program ->
    (evaluate_bindings api table mode stmt bs locals w post <->
      run_segments program locals.*2 w post).
  Proof.
    induction bs as [|[x e] bs IH] in locals,program,w |- *.
    - intros H. apply fmap_Some in H as (code & Hcode & ->).
      by apply compile_return.
    - cbn [emit_bindings]. intros H.
      apply bind_Some in H as (code & Hcode & Hrest).
      apply fmap_Some in Hrest as (tail & Htail & ->).
      cbn [evaluate_bindings run_segments].
      rewrite -(compile_return api table locals mode (Expr.Return e) _ _ _ Hcode).
      cbn [evaluate_return]. apply evaluate_continues. intros v t.
      exact (IH ((x,v) :: locals) tail t Htail).
  Qed.
End Execution.

Theorem compile_block `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    mode (b : local_block Name Id) xs program w post :
  lower_block b xs = Some program ->
  (evaluate_block api mode b xs w post <->
   run_segments api (body_pool (returning b)) mode program (body_inputs xs) w post).
Proof.
  intros H. apply lower_block_iff in H as (_ & _ & Hinputs & Hemit).
  rewrite -Hinputs. by apply emit_bindings_correct.
Qed.
