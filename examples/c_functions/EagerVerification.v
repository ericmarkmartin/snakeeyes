From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace EffectProgram
  Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size.
From SnakeEyes.Palladium Require Import Language Binding ExpressionFrame ExpressionTransition
  StackWP StackGraph StackRuns GetterHeap GetterTyping DoubleRead EagerProgram
  EagerDispatch EagerSchedule EagerResults EagerSafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph TracedCompletion EagerMethods EagerCallbacks EagerBounds.

Local Open Scope nat_scope.
Local Notation start read x n make := (Dispatching 24 [read;x;n;make] []).

Definition generated_eager_post kind read x n make w log σ (r : api_result nat nat)
    (s : EagerC.world * option nat) :=
  eager_exit kind read x n make w r (s.1.1.1,s.2) ∧
  Schedule.run kind read x n make (w,log) = (r,s.1.1) ∧
  preserved σ s.1.2 ∧ (s.1.1.2 = log -> s.1.2 = σ).

Section Agreement.
  Variable kind : Eager.failure.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (EagerC.stack kind ptr syms).
  Local Notation m := (EagerC.semantics kind ptr syms).
  Local Notation graph := (method_heap (Aux:=list nat) access_heap).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state EagerC.world nat)].

  (* The checked frame and the generated methods have the same
     observable completions. One free leaf suffices even when two
     native calls occur with different argument identities. *)
  Theorem checked_eager_exact read x n make w log σ r u :
    linked syms σ -> capacity σ 1 ->
    (frame_execution (Eager.bodies Reads.Both) (eager_checked kind) [read;x;n;make] w r u <->
      ∃ tail τ, stack_terminates p (start read x n make) (((w,log),σ),None)
        r ((u,tail),τ) ∧ preserved σ τ).
  Proof.
    intros Hlink Hspace. rewrite -eager_guarded.
    eapply iff_trans; first exact (traced_public _ _ _ (complete_eager kind ptr syms read x n make)
      _ w log σ r u (eager_predicts kind read x n make) Hlink Hspace).
    split; intros (tail & τ & Hrun & Hp); exists tail,τ; (split; [|exact Hp]).
    - by rewrite call_termination.
    - by rewrite call_termination in Hrun.
  Qed.

  Theorem generated_eager_safe read x n make w log σ :
    Forall (live (access_heap w)) [24;read;x;n;make] -> linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start read x n make) (((w,log),σ),None)
      (generated_eager_post kind read x n make w log σ).
  Proof.
    intros Hlive Hlink.
    have H : adequate (Λ:=stack_language p) NotStuck (start read x n make) (((w,log),σ),None)
        (λ out s, s.2 = pending out ∧
          stack_graph_exit m graph 24 [read;x;n;make] ((w,log),σ) out s.1).
    { apply (graph_stack_safe p m graph Σ (λ γ, method_resources syms (access_extra γ))
        _ _ _ []).
      - apply access_closed.
      - exact Hlive.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. apply compiled_eager_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[[u tail] τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hroots).
    split.
    - apply eager_observe; try done.
      exact (proj1 (EagerC.project kind ptr syms _ _ _ _ _ Hcall Hlink)).
    - exact (traced_result _ _ _ (complete_eager kind ptr syms read x n make)
        w log σ r u tail τ Hlink Hcall).
  Qed.
End Agreement.

(* No distinctness, successful dispatch or recognized attribute is
   required. The exact postcondition covers every completion. *)
Theorem eager_verified kind read x n make w :
  Forall (live (access_heap w)) [24;read;x;n;make] ->
  let p := EagerC.stack kind handles symbols_here in
  let '(r,t) := Schedule.run kind read x n make (w,[]) in
  (∃ τ, stack_terminates p (start read x n make) (((w,[]),initial_c),None) r (t,τ)
     ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck (start read x n make) (((w,[]),initial_c),None)
    (generated_eager_post kind read x n make w [] initial_c).
Proof.
  intros Hlive.
  destruct (Schedule.run _ _ _ _ _ _) as [r [u tail]] eqn:Hexact. split.
  - have H := proj1 (traced_exact _ _ _
      (complete_eager kind handles symbols_here read x n make)
      w [] initial_c r u tail methods_linked ltac:(by apply empty_capacity; vm_compute)) Hexact.
    destruct H as (τ & Hrun & Hp). exists τ. by rewrite call_termination.
  - by apply generated_eager_safe; last apply methods_linked.
Qed.

(* In the first case the descriptor survives as the returned default.
   In the second case argument evaluation reached C before the outer
   call rejected the non-string name. The third calls C twice. *)
Local Notation installed_methods := (EagerC.stack Eager.Absent handles symbols_here).
Local Notation initial := (((Installed false,[]),initial_c),None).

Example descriptor_as_default :
  ∃ τ, stack_terminates installed_methods (start 10 2 12 10) initial
      (Returned 14) ((Replaced,[14]),τ) ∧ preserved initial_c τ.
Proof.
  exact (proj1 (eager_verified Eager.Absent 10 2 12 10 (Installed false)
    ltac:(by apply check_roots_exact))).
Qed.

Example eager_error_after_echo :
  ∃ τ, stack_terminates installed_methods (start 10 2 2 10) initial
      (Raised 7) ((Replaced,[14]),τ) ∧ preserved initial_c τ.
Proof.
  exact (proj1 (eager_verified Eager.Absent 10 2 2 10 (Installed false)
    ltac:(by apply check_roots_exact))).
Qed.

Example unbound_getter_twice :
  ∃ τ, stack_terminates installed_methods (start 4 2 12 10) initial
      (Returned 2) ((Replaced,[2;14]),τ) ∧ preserved initial_c τ.
Proof.
  exact (proj1 (eager_verified Eager.Absent 4 2 12 10 (Installed false)
    ltac:(by apply check_roots_exact))).
Qed.
