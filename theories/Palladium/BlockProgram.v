From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack CallExecution Participants NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionBoundary
  FrameSteps StackWP StackNative StackGraph StackProgram SortServices
  Block BlockCheck BlockControl BlockRuns BlockTyping BlockBody.

Section Check.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation python := (block_participant api bodies).
  Local Notation m := (stack_semantics (mixed choose python native)).
  Local Notation actual := (replace_calls api (call m)).

  Theorem block_on_stack key f xs w program :
    object_block (bodies key) (length xs) = Some program ->
    Forall (live (heap w)) (body_roots (returning (bodies key))) ->
    block_services actual (body_pool (returning (bodies key))) γ heap (private_roots extra)
      SharedCalls program (body_inputs xs) w ->
    block_ready actual bodies m γ heap extra key f xs w.
  Proof.
    intros Hcheck Hlive Hservices.
    eapply object_block_ready; [exact Hcheck|done|done|].
    intros out t. by apply executed_block.
  Qed.

  (* This excludes ordinary runtime services, not effects. Shared
     calls may still mutate, raise, or run without returning. *)
  Fixpoint block_sites program :=
    match program with
    | ReturnCode code => service_sites SharedCalls code
    | SaveCode code rest => service_sites SharedCalls code ++ block_sites rest
    end.

  Lemma block_no_services table program inputs w :
    block_sites program = [] ->
    block_services actual table γ heap (private_roots extra) SharedCalls program inputs w.
  Proof.
    induction program as [code|code rest IH] in inputs,w |- *.
    - apply no_services.
    - cbn [block_sites]. intros Hnone. apply app_eq_nil in Hnone as [Hfirst Hrest].
      split; [by apply no_services|]. intros. by apply IH.
  Qed.
End Check.

Section Program.
  Context `{EqDecision Name} {W Frame Id : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable err : Id.
  Local Notation python := (block_participant api bodies).
  Local Notation native := (callbacks (W:=W) (reject_call err)).
  Definition block_program := mixed choose python native.
  Local Notation p := block_program.
  Local Notation m := (stack_semantics p).

  Context `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).

  Theorem link_block_stack :
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ key f xs w, choose f xs w = PythonFrame key ->
       block_ready (replace_calls api (call m)) bodies m γ heap extra key f xs w) ->
    ⊢ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    intros Hunary Herr Hraise Hready.
    iApply (link_native_stack m python (reject_call err) δ _ _).
    - by apply executed_echo.
    - by apply executed_relay.
    - by iApply graph_copy_reference.
    - iIntros "!>" (key) "Hcalls".
      iApply (python_block_open api bodies native m γ heap extra key δ with "Hcalls").
      by intros f xs w Hsel; apply Hready.
    - iApply (graph_fallback γ heap extra m (reject_call err) δ err).
      + by intros.
      + intros f xs w Hsel. by apply native_external_run.
      + exact Herr.
      + exact Hraise.
  Qed.
End Program.
