From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects
  Interop NativeExamples CallStack Participants CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackGraph StackNative StackProgram
  Phases JobFrame JobFrameWP.

(* Link any family of closed jobs to the native example protocol.
   A participant that takes further calls can use ordinary frame
   proofs internally. Its boundary stays independent of the ABI. *)
Section Jobs.
  Context {W Frame R : Type} `{Countable Id}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable jobs : Frame -> Id -> list Id -> sequential_job (W * option Id) R.
  Variable reply : R -> api_result Id Id.
  Variable err : Id.
  Local Notation python := (job_participant jobs reply).
  Local Notation p := (mixed choose python (callbacks (reject_call err))).
  Local Notation m := (stack_semantics p).
  Context `{!objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation core := (graph_runtime heap γ id extra).

  Theorem link_graph_jobs :
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ key, ⊢ task_spec choose jobs reply key δ core (root γ)) ->
    ⊢ call_spec m (physical δ core) (root γ) (stack_call p δ).
  Proof.
    intros Hunary Herr Hraise Hready.
    iApply (link_native_stack m python (reject_call err) δ _ _).
    - by apply executed_echo.
    - by apply executed_relay.
    - by iApply graph_copy_reference.
    - iIntros "!>" (key) "_".
      iApply (task_body choose jobs reply (callbacks (reject_call err)) key δ core (root γ)).
      iApply Hready.
    - iApply (graph_fallback γ heap extra m (reject_call err) δ err).
      + by intros.
      + intros f xs w Hsel. by apply native_external_run.
      + exact Herr.
      + exact Hraise.
  Qed.
End Jobs.
