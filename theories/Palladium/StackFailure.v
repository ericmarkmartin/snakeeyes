From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack CallExecution Participants NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameSteps FrameBody StackWP StackNative StackGraph StatementRaise StatementRaiseWP.

(* A fallback that can install an exception's context, allocate
   it or otherwise change the world. Callers recover their original
   loans together with the new pending indicator. *)
Definition rejected_call {W Id} (fail : inactive_service W Id) : positional W Id Id :=
  λ _ _ w r t, ∃ e, fail w e t ∧ r = Raised e.

Section Program.
  Context `{EqDecision Name} {W Frame Id : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable fail : inactive_service W Id.
  Local Notation python := (frame_participant api bodies).
  Local Notation native := (callbacks (rejected_call fail)).
  Definition stack_with_error := mixed choose python native.
  Local Notation p := stack_with_error.
  Local Notation m := (stack_semantics p).

  Context `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable δ : gname.
  Local Notation resources := (λ w (_ : option Id),extra w).
  Local Notation runtime := (physical δ (graph_runtime heap γ id resources)).

  Theorem link_error_stack :
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ w, ∃ e u, fail w e u) ->
    (∀ key f xs w, choose f xs w = PythonFrame key ->
       stack_frame_ready (replace_calls api (call m)) bodies m γ heap resources key f xs w) ->
    inactive_control γ heap extra fail -∗ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    intros Hunary Herr Hready. iIntros "#Herror".
    iApply (link_native_stack m python (rejected_call fail) δ _ _).
    - by apply executed_echo.
    - by apply executed_relay.
    - by iApply graph_copy_reference.
    - iIntros "!>" (key) "Hcalls".
      iApply (python_frame_open api bodies native m γ heap resources key δ with "Hcalls").
      by intros f xs w Hsel; apply Hready.
    - iIntros "!>" (f xs w Hsel) "Hf Hxs [Ht [Hg Hextra]]".
      iExists w. iFrame "Ht". iSplit.
      { iPureIntro. destruct (Herr w) as (e & u & Hfail).
        exists (Raised e),u. by exists e. }
      iIntros (r u Hr) "Ht".
      change (rejected_call fail f xs w r u) in Hr.
      destruct Hr as (e & Hfail & ->).
      iMod ("Herror" with "[//] Hg Hextra") as "[Hg Hextra]".
      iModIntro. iExists u. iSplit.
      + iPureIntro. apply native_external_run. by exists e.
      + by iFrame.
  Qed.
End Program.
