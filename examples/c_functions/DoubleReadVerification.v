From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Tracing Result Effects Attributes
  Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionTransition
  StackWP StackRuns StackGraph DescriptorGraph SavedGlobalModel GetterHeap GetterModel GetterProgram
  GetterTyping DoubleRead DoubleReadReady DoubleReadGuard DoubleReadSafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph GetterHistory FrameTailCallbacks DoubleReadHistory.

Local Open Scope nat_scope.
Import Reads.
Local Notation world := ((access_state * list nat) * state)%type.
Local Notation start alias := (Dispatching 24 [22;reader_id alias;2] []).

Definition compiled_read_post first alias w log σ (r : api_result nat nat) (s : world * option nat) :=
  let heap := access_heap s.1.1.1 in
  frame_execution (bodies first Both) (double_read_checked first) [22;reader_id alias;2]
    w r s.1.1.1 ∧
  r = double_result first alias w ∧ s.2 = pending r ∧
  s.1.1 = (double_after alias w,read_log alias w log) ∧
  preserved σ s.1.2 ∧ (used_echo alias w = false -> s.1.2 = σ) ∧
  heap_closed heap ∧
  class_field heap (λ _, []) 2 read_key = Some (current_field (double_after alias w)) ∧
  field_at heap 2 read_key = Some 13 ∧
  Forall (live heap) (caller_roots alias r) ∧
  (live (sweep heap (list_to_set_disj (caller_roots alias r))) 14 <->
    (alias = true ∧ w ≠ Replaced) ∨
    (alias = false ∧ first = true ∧ w = Installed false)).

Section Concrete.
  Variable first : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_reads first ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=list nat) access_heap).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  Lemma compiled_read_link `{!invGS Σ} γ δ :
    ⊢ call_spec (Σ:=Σ) m
      (physical δ (graph_runtime graph γ id (method_resources syms (access_extra γ))))
      (root γ) (stack_call p δ).
  Proof.
    apply (frame_host_callbacks (Σ:=Σ) dispatch access_api (bodies first) access_plan
      7 ptr syms log_hold unary (λ _ _, eq_refl) γ access_heap (access_extra γ) δ).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - intros []. apply (descriptor_live access_model 7 15 access_getters).
      intros w. by split; exists (global_plain []).
    - by iIntros (w k raw e _) "$".
    - apply read_stack_ready.
  Qed.

  (* Any inputs, including another function in either position,
     retain the checked fallback behavior through the C extension. *)
  Theorem compiled_read_visible picker read x w log σ r t :
    linked syms σ ->
    call m 24 [picker;read;x] ((w,log),σ) r t ->
    frame_execution (bodies first Both) (double_read_checked first) [picker;read;x]
      w r (erase t).
  Proof.
    intros Hlink Hcall. apply double_read_guarded.
    exact (proj1 (project_frame_host dispatch access_api (bodies first) access_plan 7
      ptr syms log_hold unary (λ _ _, eq_refl) _ _ _ _ _ Hcall Hlink)).
  Qed.

  Theorem compiled_read_safe alias w log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start alias) (((w,log),σ),None)
      (compiled_read_post first alias w log σ).
  Proof.
    intros Hlink.
    have H : adequate (Λ:=stack_language p) NotStuck (start alias) (((w,log),σ),None)
        (λ out s, s.2 = pending out ∧
          stack_graph_exit m graph 24 [22;reader_id alias;2] ((w,log),σ) out s.1).
    { apply (graph_stack_safe p m graph Σ (λ γ, method_resources syms (access_extra γ))
        _ _ _ []).
      - apply access_closed.
      - by apply check_roots_exact; destruct alias.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. apply compiled_read_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[u τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
    split; first exact (compiled_read_visible _ _ _ _ _ _ _ _ Hlink Hcall).
    destruct (proj1 (compiled_read_history first ptr syms alias w log σ Hlink) _ _ _ Hcall)
      as [-> [-> Hp]].
    have Hsame : used_echo alias w = false -> τ = σ.
    { intros Hskip.
      destruct (proj1 (compiled_read_trace first ptr syms alias w log σ _ _ Hlink) Hcall)
        as [_ Htrace]. rewrite Hskip in Htrace. by injection Htrace. }
    cbn [fst snd]. do 9 (split; first done).
    rewrite (sweep_after_double alias _ _ Hlive).
    clear - w first alias. destruct w as [[|]|], first, alias; cbn; naive_solver.
  Qed.

  Theorem compiled_read_returns alias w log σ :
    linked syms σ -> capacity σ (read_frames alias w) ->
    ∃ τ, stack_terminates p (start alias) (((w,log),σ),None)
      (double_result first alias w) ((double_after alias w,read_log alias w log),τ) ∧
      preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (proj2 (compiled_read_history first ptr syms alias w log σ Hlink) Hspace)
      as (τ & Hrun & Hp).
    exists τ. by rewrite call_termination.
  Qed.
End Concrete.

Theorem compiled_read_verified first alias w :
  let p := compiled_reads first handles symbols_here in
  (∃ τ, stack_terminates p (start alias) (((w,[]),initial_c),None)
    (double_result first alias w) ((double_after alias w,read_log alias w []),τ) ∧
    preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck (start alias) (((w,[]),initial_c),None)
    (compiled_read_post first alias w [] initial_c).
Proof.
  split.
  - apply (compiled_read_returns _ _ _ _ _ _ _ methods_linked), empty_capacity.
    unfold read_frames. by destruct (used_echo alias w); vm_compute.
  - by apply compiled_read_safe, methods_linked.
Qed.
