From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionExact
  ExpressionSequence ExpressionInterop FlowPath.

(* Compose operand paths into one call relation. No argument has to
   be pure or deterministic. The function position is evaluated first.
   Each continuation sees the state after the preceding operand. *)
Section Arguments.
  Context {W Id : Type}.
  Local Notation action := (effect W Id Id).
  Local Notation entry := (list Id -> action).
  Local Notation with_arg next x := (λ xs, next (x::xs)).

  Fixpoint ordered_arguments (args : list action) (invoke : entry) : action :=
    match args with
    | [] => invoke []
    | first::rest =>
        chain first (λ x, ordered_arguments rest (with_arg invoke x))
    end.

  (* For a universal observation, one successful branch may not hide
     a stuck continuation after a different successful operand. *)
  Fixpoint ready_arguments (args : list action) (invoke : entry) (w : W) :=
    match args with
    | [] => True
    | first::rest =>
        ∀ x t, first w (Returned x) t ->
          (∃ out u, ordered_arguments rest (with_arg invoke x) t out u) ∧
          ready_arguments rest (with_arg invoke x) t
    end.

  Context `{EqDecision Name}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable mode : observation.
  Variable locals : list (Name * datum Id).
  Local Notation operand := (evaluate api table locals mode).

  Definition operand_paths terms args :=
    Forall2 (λ e op, ∀ w, expression_path api table mode locals e w op w) terms args.

  Theorem argument_paths terms args invoke w finish k fail :
    operand_paths terms args ->
    (mode = Required -> ready_arguments args invoke w) ->
    (∀ xs t, finish (ObjectValue <$> xs) t <-> observe_effect mode (invoke xs) t k fail) ->
    (evaluate_all operand terms w finish fail <->
      observe_effect mode (ordered_arguments args invoke) w k fail).
  Proof.
    intros Hpaths. induction Hpaths as [|e first rest more He _ IH] in invoke,w,finish |- *.
    - intros _ H. apply (H []).
    - intros Hready Hfinish. cbn [evaluate_all ordered_arguments]. unfold followed.
      rewrite He observe_chain; last by intros Hr x u H; apply (Hready Hr x u H).
      apply observe_reachable. intros x u Hu. apply IH.
      + by intros Hr; apply (Hready Hr x u Hu).
      + intros xs t. by apply (Hfinish (x::xs)).
  Qed.

  Local Notation call f := (call_object api f).
  Local Notation path e w op u := (expression_path api table mode locals e w op u).

  (* An exact callee, with an arbitrary effectful argument vector. *)
  Theorem arguments_call_path callee terms args f w mid :
    expression_at api table locals callee w (Returned (ObjectValue f)) mid ->
    operand_paths terms args ->
    (mode = Required -> ready_arguments args (call f) mid) ->
    path (Expr.Call callee terms) w (ordered_arguments args (call f)) mid.
  Proof.
    intros Hf Hargs Hready k fail. cbn [evaluate]. unfold followed.
    rewrite Hf /dispatch_exit. apply argument_paths; try done.
    intros xs t. by rewrite /call_effect as_objects_values observe_lift.
  Qed.

  (* The callee may itself be a lookup or a call. Resolve dispatch
     from the saved identity and the final argument state. *)
  Theorem computed_call_path callee terms args read w mid :
    path callee w read mid ->
    operand_paths terms args ->
    (mode = Required -> ∀ f u, read mid (Returned f) u ->
      (∃ out t, ordered_arguments args (call f) u out t) ∧ ready_arguments args (call f) u) ->
    path (Expr.Call callee terms) w (chain read (λ f, ordered_arguments args (call f))) mid.
  Proof.
    intros Hf Hargs Hready k fail. cbn [evaluate]. unfold followed.
    rewrite Hf observe_chain; last by intros Hr f u H; apply (Hready Hr f u H).
    apply observe_reachable. intros f u Hu. apply argument_paths; first done.
    - by intros Hr; apply (Hready Hr f u Hu).
    - intros xs t. by rewrite /call_effect as_objects_values observe_lift.
  Qed.
End Arguments.
