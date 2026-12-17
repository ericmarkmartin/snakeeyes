From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionEval
  ExpressionEffects ExpressionTransition ExpressionBoundary StackWP StackGraph StackRuns
  GetterHeap GetterTyping DoubleRead DoubleReadGuard DoubleReadProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph CallbackBounds TraceBounds GetterHistory DoubleReadHistory
  DoubleReadVerification DoubleReadBounds.

Local Open Scope nat_scope.
Import Reads.
Local Notation world := ((access_state * list nat) * state)%type.

Lemma read_slot_bound w u : read_slots w u ≤ 1.
Proof. destruct w as [[|]|], u; cbn; lia. Qed.

Definition full_read_post first picker read x w log σ (r : api_result nat nat)
    (s : world * option nat) :=
  let u := s.1.1.1 in
  (r,u) = ReadProgram.both first picker read x w ∧ s.2 = pending r ∧
  s.1.1.2 = record_read w u log ∧ preserved σ s.1.2 ∧
  (read_slots w u = 0 -> s.1.2 = σ) ∧
  heap_closed (access_heap u) ∧
  Forall (live (access_heap u)) [exit_identity r;24;picker;read;x].

Section Agreement.
  Variable first : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_reads first ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation start picker read x := (Dispatching 24 [picker;read;x] []).
  Local Notation body := (bodies first Both).
  Local Notation graph := (method_heap (Aux:=list nat) access_heap).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  (* The budget depends only on whether this transition calls Echo.
     In particular it does not grow with the number of operand sites. *)
  Lemma compiled_read_exact picker read x w log σ r u :
    linked syms σ -> capacity σ (read_slots w u) ->
    (frame_execution body (double_read_checked first) [picker;read;x] w r u <->
      ∃ τ, stack_terminates p (start picker read x) (((w,log),σ),None)
         r ((u,record_read w u log),τ) ∧ preserved σ τ).
  Proof.
    intros Hlink Hspace. split.
    - intros Hrun. apply ReadProgram.guarded_correct in Hrun as [Hr Hu].
      have Hbound := complete_history first ptr syms picker read x w.
      destruct (ReadProgram.both first picker read x w) as [answer after].
      cbn [fst snd] in Hr,Hu. subst r u.
      destruct (proj2 (proj1 (proj2 Hbound log) σ Hlink) Hspace)
        as (τ & Hcall & Hp).
      exists τ. by rewrite call_termination.
    - intros (τ & Hrun & Hp). rewrite call_termination in Hrun.
      exact (compiled_read_visible first ptr syms picker read x _ _ _ _ _ Hlink Hrun).
  Qed.

  Theorem guard_equivalence picker read x w log σ r u :
    linked syms σ -> capacity σ 1 ->
    (frame_execution body (double_read_checked first) [picker;read;x] w r u <->
      ∃ τ, stack_terminates p (start picker read x) (((w,log),σ),None)
         r ((u,record_read w u log),τ) ∧ preserved σ τ).
  Proof.
    intros Hlink Hspace. apply compiled_read_exact; first done.
    by eapply capacity_down; first apply read_slot_bound.
  Qed.

  (* Specializing the pair reader under the picker is observationally
     exact for every positional picker. It preserves the identity of
     the returned object or error and the post-callback public state. *)
  Theorem generated_read_summary picker x w log σ r u :
    linked syms σ -> capacity σ 1 ->
    (evaluate_return (view first) table (body_locals body [picker;3;x]) Possible
      (Expr.Return read_summary) w
      (λ out t, out = tagged_exit ObjectValue r ∧ (t,pending out) = (u,pending r)) <->
      ∃ τ, stack_terminates p (start picker 3 x) (((w,log),σ),None)
         r ((u,record_read w u log),τ) ∧ preserved σ τ).
  Proof.
    intros Hlink Hspace. rewrite -double_read_summary double_read_guarded.
    by apply guard_equivalence.
  Qed.

  Theorem full_read_safe picker read x w log σ :
    Forall (live (access_heap w)) [24;picker;read;x] ->
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start picker read x) (((w,log),σ),None)
      (full_read_post first picker read x w log σ).
  Proof.
    intros Hlive Hlink.
    have H : adequate (Λ:=stack_language p) NotStuck (start picker read x) (((w,log),σ),None)
        (λ out s, s.2 = pending out ∧
          stack_graph_exit m graph 24 [picker;read;x] ((w,log),σ) out s.1).
    { apply (graph_stack_safe p m graph Σ (λ γ, method_resources syms (access_extra γ))
        _ _ _ []).
      - apply access_closed.
      - exact Hlive.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. apply compiled_read_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[u τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hroots).
    have Hbound := complete_history first ptr syms picker read x w.
    unfold full_read_post.
    destruct (ReadProgram.both first picker read x w) as [answer after].
    destruct (proj2 Hbound log) as [Hnative Hsame].
    destruct (proj1 (Hnative σ Hlink) _ _ _ Hcall) as [-> [-> Hp]].
    cbn [fst snd]. do 4 (split; first done). split; last done.
    intros Hskip. apply (Hsame Hskip σ) in Hcall as [_ [= Hτ]]. done.
  Qed.
End Agreement.

(* For all initially live arguments the evaluator predicts a genuine
   completion. This statement does not require validity of the callee
   arities, successful reads, or disjointness of the arguments. *)
Theorem all_readers_verified first picker read x w :
  Forall (live (access_heap w)) [24;picker;read;x] ->
  let p := compiled_reads first handles symbols_here in
  let '(r,u) := ReadProgram.both first picker read x w in
  (∃ τ, stack_terminates p (Dispatching 24 [picker;read;x] []) (((w,[]),initial_c),None)
    r ((u,record_read w u []),τ) ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck (Dispatching 24 [picker;read;x] [])
    (((w,[]),initial_c),None) (full_read_post first picker read x w [] initial_c).
Proof.
  intros Hlive. have Hrun := ReadProgram.guarded_correct first picker read x w.
  destruct (ReadProgram.both first picker read x w) as [r u].
  split.
  - apply (guard_equivalence first handles symbols_here picker read x w [] initial_c
      r u methods_linked); first by apply empty_capacity; vm_compute.
    apply Hrun. done.
  - by apply full_read_safe; last apply methods_linked.
Qed.
