From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionLower ExpressionFrame
  OperandSort ExpressionSort SortCheck Block BlockCheck StaticEval.

Section Static.
  Context `{EqDecision Name}.
  Variable nc nn : nat.
  Implicit Types (env : list (Name * operand_sort)).

  Fixpoint static_bindings (bs : bindings Name) env :=
    match bs with
    | [] => Some env
    | (name,rhs)::rest => static_eval nc nn env rhs ≫= λ s,
        static_bindings rest ((name,s)::env)
    end.

  Lemma static_append first rest env :
    static_bindings (first ++ rest) env =
      static_bindings first env ≫= static_bindings rest.
  Proof.
    induction first as [|[name rhs] first IH] in env |- *; first done.
    cbn [static_bindings app]. destruct (static_eval nc nn env rhs); last done. apply IH.
  Qed.

  Definition static_result bs env stmt :=
    let 'Expr.Return e := stmt in static_bindings bs env ≫= λ out, static_eval nc nn out e.

  Lemma static_segments bs env stmt :
    static_result bs env stmt =
      emit_bindings bs (Layout env.*1 nc nn) stmt ≫= check_segments (typed_layout env nc nn).
  Proof.
    destruct stmt as [e]. unfold static_result.
    induction bs as [|[name rhs] bs IH] in env |- *.
    - cbn [emit_bindings lower_return static_bindings mbind option_bind]. rewrite static_checked.
      by destruct (emit_expression _ _).
    - cbn [static_bindings emit_bindings]. rewrite static_checked.
      destruct (emit_expression (Layout env.*1 nc nn) rhs) as [code|]; last done.
      cbn [mbind option_bind]. unfold extend_layout. cbn [local_names constant_count name_count].
      destruct (check_result (typed_layout env nc nn) code) as [s|] eqn:H.
      + pose proof (IH ((name,s)::env)) as Hb.
        rewrite Hb. cbn [fmap list_fmap map fst].
        destruct (emit_bindings bs _ _) as [rest|]; last done.
        cbn [fmap option_fmap option_map check_segments mbind option_bind]. by rewrite H.
      + destruct (emit_bindings bs _ _) as [rest|]; last done.
        cbn [fmap option_fmap option_map check_segments mbind option_bind]. by rewrite H.
  Qed.
End Static.

Definition parameter_sorts {Name} (names : list Name) argc :=
  zip names (replicate argc RefSort).

Section Analysis.
  Context `{EqDecision Name} {Id : Type}.
  Variable b : local_block Name Id.
  Local Notation body := (returning b).
  Local Notation table := (body_pool body).
  Local Notation params := (formals body).
  Local Notation nc := (length (constants table)).
  Local Notation nn := (length (name_literals table)).

  (* The result also reflects every rejection, including invalid pool
     indices, unresolved names, duplicate parameters and wrong arity. *)
  Theorem static_block argc :
    fst <$> analyze_block b argc =
      if bool_decide (NoDup params ∧ argc = length params) then
        static_result nc nn (initializers b) (parameter_sorts params argc)
          (body_statement body)
      else None.
  Proof.
    unfold analyze_block, emit_block. case_bool_decide as H; last done.
    rewrite static_segments /typed_layout /parameter_sorts fst_zip ?snd_zip;
      try (rewrite length_replicate; lia).
    unfold body_layout. destruct (emit_bindings _ _ _) as [program|]; last done.
    cbn [mbind option_bind]. by destruct (check_segments _ _).
  Qed.
End Analysis.

Lemma static_frame `{EqDecision Name} {Id} (body : expression_body Name Id) argc :
  is_Some (analyze_frame body argc) <->
    fst <$> analyze_block (Block [] body) argc = Some RefSort.
Proof.
  rewrite -(fmap_is_Some ReturnCode) -object_single /object_block.
  destruct (analyze_block _ _) as [[[|] program]|]; naive_solver.
Qed.
