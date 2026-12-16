From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack NativeExamples.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameChecked StackWP StackGraph StackProgram ForcedSteps ForcedStack ForcedFrame
  SavedGlobalModel SavedGlobalGraph SavedGlobalProgram Invocation InvocationContracts
  InvocationCycle.

Lemma cycle_python f xs w key :
  cycle_select f xs w = PythonFrame key -> xs = [5].
Proof.
  rewrite /cycle_select /checked_dispatch /cycle_guard.
  case_bool_decide as H; first by intros _; apply H.
  by rewrite /cycle_base; case_bool_decide.
Qed.

Lemma cycle_native f xs w key :
  cycle_select f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  rewrite /cycle_select /checked_dispatch /cycle_guard.
  case_bool_decide; first done. rewrite /cycle_base. case_bool_decide as Hlen; last done.
  intros _. destruct xs as [|x [|y xs]]; try done. by exists x.
Qed.

Section Service.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime binding_heap γ id (λ _ _, emp%I))).
  Local Notation contract m := (call_spec m runtime (root γ) (stack_call cycle_program δ)).

  Theorem cycle_service : ⊢ contract cycle_calls.
  Proof.
    apply (link_graph_stack cycle_select binding_api cycle_body 7 γ binding_heap
      (λ _ _, emp%I) δ).
    - apply cycle_native.
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - intros key f xs w H. apply cycle_python in H as ->.
      apply checked_on_stack; first done.
      constructor; [by exists (global_plain [])|done].
  Qed.

  (* Just as for any client using partial correctness, the original
     contract says what to return if this invocation completes. *)
  Theorem cycle_partial : ⊢ contract old_calls.
  Proof.
    iApply (checked_call_spec _ _ _ _ _ _ _ old_evidence). by iApply cycle_service.
  Qed.
End Service.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].
Local Notation start ks := (Dispatching 5 [5] ks).
Local Notation lang := (stack_language cycle_program).

(* This invocation always has a next step, even though no finite
   execution can produce either a return value or an exception. *)
Theorem cycle_safe w :
  adequate (Λ:=lang) NotStuck (start []) (w,None) (λ _ _, False).
Proof.
  pose proof (graph_stack_safe cycle_program cycle_calls binding_heap resources
    (λ _ _ _, emp%I) 5 [5] w [] (binding_closed w)) as Hsafe.
  have Hlive : Forall (live (binding_heap w)) [5;5].
  { constructor; first by exists (global_plain [6]).
    constructor; [by exists (global_plain [6])|done]. }
  specialize (Hsafe Hlive).
  have Hrun : adequate (Λ:=lang) NotStuck (start []) (w,None)
      (λ r σ, σ.2 = pending r ∧ stack_graph_exit cycle_calls binding_heap 5 [5] w r σ.1).
  { apply Hsafe; [by iIntros (γ) "_ _ _"|by intros; apply cycle_service]. }
  apply adequate_alt. intros threads σ Hsteps.
  destruct (proj1 (adequate_alt _ _ _ _) Hrun _ _ Hsteps) as [Hpost Hprogress].
  split; last done. intros out rest Hdone. destruct (Hpost _ _ Hdone) as [_ [Hcall _]].
  by apply (no_completed_cycle _ _ _ Hcall).
Qed.

Definition cycle_address : (frame_save nat + unit)%type :=
  inl (FrameSave (Pools [] []) (body_inputs [5]) [] []).

Lemma cycle_once ks w :
  forced (stack_sequence cycle_program) 4 (start ks) (w,None)
    (start (cycle_address :: ks)) (w,None).
Proof.
  apply force_dispatch.
  do 2 (eapply force_python;
    [eapply unique_instruction with (out := Returned (ObjectValue 5)) (after := w); done|]).
  eapply force_python.
  - apply (unique_request binding_api (Pools [] []) (body_inputs [5]) 5 [5] [] [] w).
  - constructor.
Qed.

Theorem cycle_prefix n w :
  language.nsteps (Λ:=lang) (n * 4) ([start []],(w,None)) []
    ([start (replicate n cycle_address)],(w,None)).
Proof.
  apply (forced_run (stack_sequence cycle_program)). induction n; first constructor.
  rewrite Nat.mul_succ_l.
  exact (forced_append _ _ _ _ _ _ _ _ _ IHn (cycle_once _ w)).
Qed.
