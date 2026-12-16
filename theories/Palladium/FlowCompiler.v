From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionLower
  ExpressionCompiler ExpressionFrame Block BlockCompiler Flow.

Section Compiler.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable table : pools Id.
  Variable mode : observation.
  Local Notation run inputs code w := (stack_return api table inputs mode code [] w).

  Fixpoint run_routes program inputs w (post : expression_result Id -> W -> Prop) : Prop :=
    match program with
    | ExitRoute c => run inputs c w post
    | BindRoute c rest => run inputs c w
        (λ r, match r with
              | Returned v => λ t, run_routes rest (v :: inputs) t post
              | Raised e => post (Raised e)
              end)
    | TestRoute c yes no => run inputs c w
        (λ r, match r with
              | Returned v => λ t,
                  match branch_bit boolean v with
                  | Some true => run_routes yes inputs t post
                  | Some false => run_routes no inputs t post
                  | None => False
                  end
              | Raised e => post (Raised e)
              end)
    end.

  Context `{EqDecision Name}.
  Local Notation source := (evaluate_flow api boolean table mode).
  Theorem emit_flow_correct (path : Flow.script Name) locals program w post :
    emit_flow (frame_layout table locals) path = Some program ->
    (source path locals w post <-> run_routes program locals.*2 w post).
  Proof.
    induction path as [stmt|x e next IH|test yes IHyes no IHno] in locals,program,w |- *.
    - intros (c & Hc & ->)%fmap_Some. by apply compile_return.
    - intros (c & Hc & Hrest)%bind_Some. apply fmap_Some in Hrest as (tail & Htail & ->).
      cbn [evaluate_flow run_routes].
      rewrite -(compile_return api table locals mode (Expr.Return e) _ _ _ Hc).
      cbn [evaluate_return]. apply evaluate_continues. intros v t.
      exact (IH ((x,v)::locals) tail t Htail).
    - intros (c & Hc & Hrest)%bind_Some. apply bind_Some in Hrest as (p & Hp & Hq).
      apply fmap_Some in Hq as (q & Hq & ->).
      cbn [evaluate_flow run_routes].
      rewrite -(compile_return api table locals mode (Expr.Return test) _ _ _ Hc).
      cbn [evaluate_return]. apply evaluate_continues. intros v t.
      destruct (branch_bit boolean v) as [[|]|]; [by apply IHyes|by apply IHno|done].
  Qed.

  Lemma evaluate_straight (bs : bindings Name) stmt locals w post :
    source (Flow.from_bindings bs (Flow.Finish stmt)) locals w post <->
    evaluate_bindings api table mode stmt bs locals w post.
  Proof.
    induction bs as [|[x e] rest IH] in locals,w |- *; first done.
    cbn [Flow.from_bindings evaluate_flow evaluate_bindings].
    apply evaluate_continues. by intros v t; apply IH.
  Qed.
End Compiler.

(* The same theorem covers a possible result and an all-successors
   proof. Evaluating a test can change the world of its selected arm. *)
Theorem compile_routine `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    boolean mode (b : Flow.routine Name Id) xs program w post :
  lower_routine b xs = Some program ->
  (evaluate_routine api boolean mode b xs w post <->
   run_routes api boolean (Flow.table b) mode program (body_inputs xs) w post).
Proof.
  intros (_ & _ & Hinputs & Hemit)%lower_routine_iff. rewrite -Hinputs.
  by apply emit_flow_correct.
Qed.

Fixpoint straight_line (program : segments) :=
  match program with
  | ReturnCode c => ExitRoute c
  | SaveCode c next => BindRoute c (straight_line next)
  end.

Lemma emit_straight `{EqDecision Name} (bs : bindings Name) scope stmt :
  emit_flow scope (Flow.from_bindings bs (Flow.Finish stmt)) =
    straight_line <$> emit_bindings bs scope stmt.
Proof.
  induction bs as [|[x e] rest IH] in scope |- *.
  - cbn [Flow.from_bindings emit_flow emit_bindings]. by destruct (lower_return _ _).
  - cbn [Flow.from_bindings emit_flow emit_bindings].
    destruct (emit_expression _ _) as [c|]; last done. cbn [mbind option_bind].
    rewrite IH. by destruct (emit_bindings _ _ _).
Qed.

Theorem lower_straight `{EqDecision Name} {Id} (b : local_block Name Id) xs :
  lower_routine (Flow.from_block b) xs = straight_line <$> lower_block b xs.
Proof.
  rewrite /lower_routine /emit_routine /lower_block /emit_block.
  cbn [Flow.from_block Flow.entry Flow.parameters]. case_bool_decide; last done.
  by rewrite emit_straight.
Qed.

Theorem straight_preserves `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    boolean mode (b : local_block Name Id) xs w post :
  evaluate_routine api boolean mode (Flow.from_block b) xs w post <->
  evaluate_block api mode b xs w post.
Proof. apply evaluate_straight. Qed.
