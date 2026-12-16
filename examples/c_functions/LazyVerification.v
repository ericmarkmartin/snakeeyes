From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP StackRuns
  StackGraph FrameTrace SavedGlobalModel SavedGlobalProgram LazyModel LazyGraph LazySupport
  LazyTyping LazyOutcome.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph RelayHistory FlowCallbacks LazyHistory.

Local Open Scope nat_scope.
Local Notation world := ((binding_state * list nat) * state)%type.
Local Notation start y := (Dispatching 10 [2;y] []).

Definition lazy_post take bit y w log σ (r : api_result nat nat) (s : world * option nat) :=
  let heap := lazy_heap s.1.1.1 in
  r = selected_answer take bit y w ∧ s.2 = pending r ∧
  s.1.1 = (EchoInstalled,lazy_log take bit y w log) ∧
  preserved σ s.1.2 ∧ (invokes_echo take bit w = false -> s.1.2 = σ) ∧
  heap_closed heap ∧ Forall (live heap) [exit_identity r;10;2;y] ∧
  field_at heap 11 target_key = Some 8.

Section Concrete.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable take bit : bool.
  Local Notation p := (compiled_lazy ptr syms take bit).
  Local Notation m := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=list nat) lazy_heap).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  Lemma compiled_lazy_link `{!invGS Σ} γ δ :
    ⊢ call_spec (Σ:=Σ) m
      (physical δ (graph_runtime graph γ id (method_resources syms (lazy_extra γ))))
      (root γ) (stack_call p δ).
  Proof.
    apply (flow_callbacks (Σ:=Σ) lazy_dispatch binding_api read_bit (lazy_bodies take bit)
      7 ptr syms record_increment lazy_unary (λ _ _, eq_refl) γ lazy_heap (lazy_extra γ) δ).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - apply lazy_ready.
  Qed.

  Theorem compiled_lazy_safe y w log σ :
    linked syms σ -> live (lazy_heap w) y ->
    adequate (Λ:=stack_language p) NotStuck (start y) (((w,log),σ),None)
      (lazy_post take bit y w log σ).
  Proof.
    intros Hlink Hy.
    have H : adequate (Λ:=stack_language p) NotStuck (start y) (((w,log),σ),None)
        (λ out s, s.2 = pending out ∧ stack_graph_exit m graph 10 [2;y] ((w,log),σ) out s.1).
    { apply (graph_stack_safe p m graph Σ (λ γ, method_resources syms (lazy_extra γ))
        _ _ _ []).
      - apply lazy_closed.
      - constructor; first by exists (global_plain [9;11]).
        constructor; first by exists global_receiver. by constructor.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. apply compiled_lazy_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[u τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
    destruct (proj1 (lazy_history ptr syms take bit y w log σ Hlink) _ _ _ Hcall)
      as [-> [-> Hp]].
    have Hsame : invokes_echo take bit w = false -> τ = σ.
    { intros Hskip. apply (lazy_untouched ptr syms take bit y w log σ Hskip)
        in Hcall as [_ [= _ Hsame]]. done. }
    unfold lazy_post. cbn [fst snd]. split; first done. split; first done.
    split; first done. split; first done. split; first done. split; first done. by split.
  Qed.

  Theorem compiled_lazy_returns y w log σ :
    linked syms σ -> capacity σ (lazy_frames take bit w) ->
    ∃ τ, stack_terminates p (start y) (((w,log),σ),None)
      (selected_answer take bit y w) ((EchoInstalled,lazy_log take bit y w log),τ)
      ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (proj2 (lazy_history ptr syms take bit y w log σ Hlink) Hspace) as (τ & Hrun & Hp).
    exists τ. by rewrite call_termination.
  Qed.
End Concrete.

(* The actual generated C Echo body runs once, or the operand is
   skipped entirely. The increment import is recorded in the private
   list even when the *outer* call then fails its arity check. *)
Theorem compiled_lazy_verified take bit y w :
  live (lazy_heap w) y ->
  let p := compiled_lazy handles symbols_here take bit in
  (∃ τ, stack_terminates p (start y) (((w,[]),initial_c),None)
    (selected_answer take bit y w) ((EchoInstalled,lazy_log take bit y w []),τ)
    ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck (start y) (((w,[]),initial_c),None)
    (lazy_post take bit y w [] initial_c).
Proof.
  intros Hy. split.
  - apply (compiled_lazy_returns _ _ _ _ _ _ _ _ methods_linked), empty_capacity.
    unfold lazy_frames. by destruct (invokes_echo take bit w); vm_compute.
  - by apply compiled_lazy_safe; first apply methods_linked.
Qed.
