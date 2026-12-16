From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack
  CallExecution ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Reference ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding HandlerAssets PhaseRuns StackWP
  StackRuns StackGraph ExpressionTransition HandledRead HandledProgram HandledSafety.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.State Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms HandledClient.

Local Open Scope nat_scope.

Section Installed.
  Variable ptr : pointers nat.
  Variable client api : addr.
  Definition compiled_getter := handled_client ptr client api (id : handler_stack nat -> _).
  Definition compiled_inspect := inspect_program compiled_getter.
  Local Notation p := compiled_inspect.
  Local Notation valid := (λ w : handler_stack nat * state,handled_link client api w.2).
  Local Notation scope := (@fst (handler_stack nat) state).
  Local Notation start f := (Dispatching 53 [f] []).

  Lemma compiled_result w : valid w -> ∀ x u,
    job_finishes compiled_getter (w,None) x (u,None) <->
      x = visible_handler (scope w) ∧ u = w.
  Proof.
    destruct w as [s σ]. intros H x u.
    rewrite /compiled_getter (handled_raw ptr client api _ s σ _ _ _ H). naive_solver.
  Qed.

  (* Every terminating C execution projects to the logical stack.
     Conversely a completing execution exists whenever the logical
     program completes. The C branch can also loop forever. *)
  Theorem compiled_projects s σ f r u τ :
    handled_link client api σ ->
    (stack_terminates p (start f) ((s,σ),None) r (u,τ) <->
     stack_terminates inspect_public (start f) (s,None) r u ∧ τ = σ).
  Proof.
    intros Hlink. rewrite !call_termination.
    rewrite (inspect_outcome compiled_getter s f (s,σ) (compiled_result (s,σ) Hlink)).
    have Hraw : ∀ x u, job_finishes public_reader (s,None) x (u,None) <->
      x = visible_handler s ∧ u = s.
    { intros x y. rewrite /public_reader read_current_run. naive_solver. }
    rewrite (inspect_outcome public_reader s f s Hraw). naive_solver.
  Qed.

  Theorem compiled_inspect_safe s σ f :
    handled_link client api σ ->
    Forall (live inspect_heap) (handled_ids s) -> live inspect_heap f ->
    adequate (Λ:=stack_language p) NotStuck (start f) ((s,σ),None)
      (λ r τ, r = inspect_answer f s ∧ τ = ((s,σ),pending r) ∧
        heap_closed inspect_heap ∧ Forall (live inspect_heap) (exit_identity r :: 53 :: [f])).
  Proof.
    intros Hlink Hlive Harg.
    apply (inspect_safe scope valid compiled_getter compiled_result); try done.
    intros Hinv γ δ. apply (handled_client_wp ptr client api id γ δ).
    by intros v err; iIntros "#$".
  Qed.
End Installed.

(* Start with the generated helper installed. The single import
   is PyErr_GetHandledException, at a separate address. *)
Definition getter_state : state :=
  {| st_heap := {| hs_heap := ∅; hs_allocs := ∅ |};
     st_fntbl := {[ 128%Z := impl_client_get_handled (fn_loc 144%Z) ]} |}.

Lemma getter_linked : handled_link 128%Z 144%Z getter_state.
Proof. split; cbn [getter_state st_fntbl]; by simplify_map_eq. Qed.

Definition getter_program := compiled_inspect handles 128%Z 144%Z.

Theorem getter_verified s f :
  Forall (live inspect_heap) (handled_ids s) -> live inspect_heap f ->
  stack_terminates getter_program (Dispatching 53 [f] []) ((s,getter_state),None)
    (inspect_answer f s) (s,getter_state) ∧
  adequate (Λ:=stack_language getter_program) NotStuck (Dispatching 53 [f] [])
    ((s,getter_state),None)
    (λ r σ, r = inspect_answer f s ∧ σ = ((s,getter_state),pending r) ∧
      heap_closed inspect_heap ∧ Forall (live inspect_heap) (exit_identity r :: 53 :: [f])).
Proof.
  intros Hlive Harg. split.
  - apply (compiled_projects _ _ _ _ _ _ _ _ _ getter_linked).
    split; last done. by apply public_reader_verified.
  - by apply (compiled_inspect_safe _ _ _ _ _ _ getter_linked).
Qed.
