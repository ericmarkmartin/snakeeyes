From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackLink Expression
  ExpressionFrame FrameControl FrameBody FrameSteps FrameChecked Phases JobFrame JobFrameWP.

(* Programs can put the small-step job on the native side of
   the dispatch table. Every Python frame can then call a native
   entry or another checked frame, using the same shared contract. *)
Section Registry.
  Context `{EqDecision Name} {W Frame Native R : Type} `{Countable Id}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable jobs : option Native -> Id -> list Id -> sequential_job (W * option Id) R.
  Variable reply : R -> api_result Id Id.
  Local Notation python := (frame_participant api bodies).
  Local Notation native := (job_participant jobs reply).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Context `{!objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation shared := (physical δ core).
  Local Notation hold := (root γ).

  Theorem link_job_registry :
    (∀ key f xs w, choose f xs w = PythonFrame key ->
       check_frame (bodies key) (length xs) = true ∧
       Forall (live (heap w)) (body_roots (bodies key))) ->
    (□ ∀ key, native_task_spec choose jobs reply key δ core hold) -∗
    call_spec m shared hold (stack_call p δ).
  Proof.
    iIntros (Hchecked) "#Hnative".
    iApply (link_stack p δ m core hold); first done.
    iIntros "!>" ([key|key|]) "#Hlink".
    - iApply (python_frame_open api bodies native m γ heap extra key δ with "Hlink").
      intros f xs w Hsel. destruct (Hchecked _ _ _ _ Hsel) as [Hcheck Hlive].
      by apply checked_on_stack.
    - iApply (native_task_body choose python jobs reply (Some key) δ core hold).
      iApply "Hnative".
    - iApply (native_task_body choose python jobs reply None δ core hold).
      iApply "Hnative".
  Qed.
End Registry.
