From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Tracing Result Effects Attributes
  Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP StackRuns
  StackGraph FrameTrace DescriptorGraph SavedGlobalModel GetterHeap GetterModel GetterProgram
  GetterOutcome GetterTyping GetterSafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph FlowTailCallbacks GetterHistory.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.
Local Notation start again := (Dispatching (reader again) [2] []).

Definition getter_post again w log σ (r : api_result nat nat) (s : world * option nat) :=
  let heap := access_heap s.1.1.1 in
  r = read_outcome again w ∧ s.2 = pending r ∧
  s.1.1 = (Replaced,getter_log w log) ∧
  preserved σ s.1.2 ∧ (calls_getter_echo w = false -> s.1.2 = σ) ∧
  heap_closed heap ∧ class_field heap (λ _, []) 2 read_key = Some 11 ∧
  Forall (live heap) [exit_identity r;reader again;2] ∧
  (live (sweep heap (retained_after (reader again) r)) 14 <->
    again = false ∧ w = Installed false).

Section Concrete.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_access ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=list nat) access_heap).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  Lemma compiled_getter_link `{!invGS Σ} γ δ :
    ⊢ call_spec (Σ:=Σ) m
      (physical δ (graph_runtime graph γ id (method_resources syms (access_extra γ))))
      (root γ) (stack_call p δ).
  Proof.
    apply (host_callbacks (Σ:=Σ) access_dispatch access_api no_bits access_bodies access_plan
      7 ptr syms log_hold access_unary (λ _ _, eq_refl) γ access_heap (access_extra γ) δ).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - intros []. apply (descriptor_live access_model 7 15 access_getters).
      intros w. by split; exists (global_plain []).
    - by iIntros (w k raw e _) "$".
    - apply access_ready.
  Qed.

  Theorem compiled_getter_safe again w log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start again) (((w,log),σ),None)
      (getter_post again w log σ).
  Proof.
    intros Hlink.
    have H : adequate (Λ:=stack_language p) NotStuck (start again) (((w,log),σ),None)
        (λ out s, s.2 = pending out ∧
          stack_graph_exit m graph (reader again) [2] ((w,log),σ) out s.1).
    { apply (graph_stack_safe p m graph Σ (λ γ, method_resources syms (access_extra γ))
        _ _ _ []).
      - apply access_closed.
      - by apply check_roots_exact; destruct again.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. apply compiled_getter_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[u τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
    destruct (proj1 (getter_history ptr syms again w log σ Hlink) _ _ _ Hcall)
      as [-> [-> Hp]].
    have Hsame : calls_getter_echo w = false -> τ = σ.
    { intros Hskip. apply (getter_untouched ptr syms again w log σ Hskip)
        in Hcall as [_ [= _ Hsame]]. done. }
    unfold getter_post. cbn [fst snd]. do 8 (split; first done).
    have Hfn : reader again ≠ 14 by destruct again.
    rewrite (sweep_reader _ _ Hfn Hlive).
    clear - w again. destruct w as [[|]|], again; cbn; naive_solver.
  Qed.

  Theorem compiled_getter_returns again w log σ :
    linked syms σ -> capacity σ (getter_frames w) ->
    ∃ τ, stack_terminates p (start again) (((w,log),σ),None)
      (read_outcome again w) ((Replaced,getter_log w log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (proj2 (getter_history ptr syms again w log σ Hlink) Hspace) as (τ & Hrun & Hp).
    exists τ. by rewrite call_termination.
  Qed.
End Concrete.

(* The increment log is invisible at the language boundary. In the
   two-read success case Echo actually retained the old descriptor
   even though the final result is the newly visible instance value. *)
Theorem compiled_getter_verified again w :
  let p := compiled_access handles symbols_here in
  (∃ τ, stack_terminates p (start again) (((w,[]),initial_c),None)
    (read_outcome again w) ((Replaced,getter_log w []),τ) ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck (start again) (((w,[]),initial_c),None)
    (getter_post again w [] initial_c).
Proof.
  split.
  - apply (compiled_getter_returns _ _ _ _ _ _ methods_linked), empty_capacity.
    unfold getter_frames. by destruct (calls_getter_echo w); vm_compute.
  - by apply compiled_getter_safe, methods_linked.
Qed.
