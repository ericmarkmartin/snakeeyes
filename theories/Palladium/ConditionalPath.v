From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionSequence ExpressionInterop ExpressionFrame ArgumentSequence FlowCheck FlowRuns
  Conditional ConditionalPlan ConditionalCompiler ConditionalTruth ConditionalExact.

(* A prefix can be exact even when the next call chooses fresh resource
   identities or has no completed run. Keep the last part relational.
   [u] is the state reached by the prefix, [op] runs from there. *)
Section Paths.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable truth : Id -> effect W bool Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable mode : observation.
  Local Notation run := (evaluate_term api truth table locals mode).
  Local Notation term := (term_at api truth table locals).
  Local Notation args := (terms_at api truth table locals).
  Local Notation obj x := (Returned (ObjectValue x)).

  Definition term_path e w (op : effect W Id Id) u :=
    ∀ k fail, run e w k fail <->
      observe_effect mode op u (λ x, k (ObjectValue x)) fail.

  Lemma value_path e w x t :
    term e w (obj x) t -> term_path e w (succeed x) t.
  Proof. intros H k fail. by rewrite H observe_success. Qed.

  Lemma call_path f es w fn mid xs u :
    term f w (obj fn) mid -> args es mid (Returned xs) u ->
    term_path (Conditional.Call f es) w (call_object api fn xs) u.
  Proof.
    intros Hf Hargs k fail. cbn [evaluate_term]. unfold followed.
    by rewrite Hf /dispatch_exit Hargs /dispatch_exit /call_effect as_objects_values observe_lift.
  Qed.

  Lemma guard_path take e rhs w x u b t op z :
    term e w (obj x) u -> effect_at (truth x) u (Returned b) t ->
    (if Bool.eqb take b then term_path rhs t op z
      else effect_at op z (Returned x) t) ->
    term_path (Conditional.Guard take e rhs) w op z.
  Proof.
    intros He Hb Hnext k fail. cbn [evaluate_term]. unfold followed.
    rewrite He /dispatch_exit /operand_truth (observe_at _ _ _ _ _ _ _ Hb) /dispatch_exit.
    destruct (Bool.eqb take b); first apply Hnext.
    by rewrite (observe_at _ _ _ _ _ _ _ Hnext).
  Qed.

  (* The callee is evaluated once. The argument prefix may mutate
     the world. An exception in the final argument skips dispatch. *)
  Lemma last_argument_path f prefix e w fn mid xs t op z :
    term f w (obj fn) mid -> args prefix mid (Returned xs) t ->
    term_path e t op z ->
    (mode = Required -> ∀ y u, op z (Returned y) u ->
      ∃ r a, call_object api fn (xs ++ [y]) u r a) ->
    term_path (Conditional.Call f (prefix ++ [e])) w
      (chain op (λ y, call_object api fn (xs ++ [y]))) z.
  Proof.
    intros Hf Hargs He Hprogress k fail. cbn [evaluate_term]. unfold followed.
    rewrite Hf /dispatch_exit (evaluate_all_app _ (term_continues _ _ _ _ _))
      Hargs /dispatch_exit. cbn [evaluate_all]. unfold followed. rewrite He.
    rewrite observe_chain; last done. apply observe_continues. intros y u.
    rewrite /call_effect as_objects_app as_objects_values /=. by rewrite observe_lift.
  Qed.
End Paths.

Theorem path_on_stack `{EqDecision Name} {W Id : Type}
    (api : expression_runtime W Id) truth boolean table slot code (params : list Name) e
    xs program w op z :
  supplies_truth api truth boolean table slot ->
  object_flow (generate_routine slot code params table e) (length xs) = Some program ->
  term_path api truth table (zip params (body_inputs xs)) Possible e w op z ->
  ∀ r u, flow_execution (generate_routine slot code params table e) api boolean xs w r u <->
    op z r u.
Proof.
  intros Hinstall Hcheck Hpath r u.
  rewrite (checked_term _ _ _ _ _ Hinstall _ _ _ _ _ _ _ _ Hcheck) /return_term Hpath.
  split.
  - intros ([v|err] & t & Hop & Hpost); destruct r;
      cbn in Hpost; destruct Hpost as [Heq ->]; simplify_eq; done.
  - intros Hop. exists r,u. split; first done. by destruct r.
Qed.
