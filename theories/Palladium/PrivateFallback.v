From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack CallExecution Participants NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  ExpressionProduct ExpressionTransition FrameControl FrameSteps FrameBody FrameProducts
  StackWP StackNative StackGraph StackProgram PrivateCallbacks PrivateTrace.

Section Link.
  Context `{EqDecision Name} {W Frame Aux : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state (W*Aux) Id)}.
  Variable record_call : Id -> list Id -> Aux -> Aux.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable err : Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : Aux -> iProp Σ.
  Variable δ : gname.
  Local Notation service := (logging_service (W:=W) record_call (reject_call err)).
  Local Notation native := (callbacks service).
  Local Notation python := (frame_participant (extend_expression Aux api) bodies).
  Local Notation p := (logging_program record_call (reject_call err) choose api bodies).
  Local Notation high := (stack_semantics (stack_program choose api bodies err)).
  Local Notation low := (stack_semantics p).
  Local Notation graph := (λ v : W*Aux, heap v.1).
  Local Notation resources := (λ (v : W*Aux) e, (extra v.1 e ∗ private v.2)%I).
  Local Notation runtime := (physical δ (graph_runtime graph γ id resources)).
  Hypothesis Hlive : ∀ w, live (heap w) err.
  Hypothesis Hraise : ∀ w, extra w None ==∗ extra w (Some err).
  Hypothesis Hrecord : ∀ f xs s, private s ==∗ private (record_call f xs s).

  (* A rejected invocation now has a private effect. The exception
     acquires an independent root, even if it aliases an argument. *)
  Lemma logging_external :
    ⊢ body_spec low runtime (root γ) OtherEntry (external_entry service δ).
  Proof.
    iIntros "!>" (f xs [w s] Hsel) "Hf Hxs [Ht [Hstate [He Hprivate]]]".
    iExists (w,s). iFrame "Ht". iSplit.
    { iPureIntro. by exists (Raised err), (w,record_call f xs s). }
    iIntros (r [u t] Hr) "Ht". destruct Hr as [[-> Hu] Ht].
    cbn [fst snd] in Hu, Ht. subst u t.
    iDestruct "Hstate" as (rs) "[Hs _]".
    iMod (root_acquire _ _ _ err (Hlive w) with "Hs") as "[Hs Herr]".
    iMod (Hraise with "He") as "He".
    iMod (Hrecord f xs s with "Hprivate") as "Hprivate".
    iModIntro. iExists (w,record_call f xs s).
    iSplit; first by iPureIntro; apply native_external_run.
    iFrame "Hf Hxs Ht He Hprivate". iExists _. by iFrame.
  Qed.

  (* Reuse the original Python derivations. Only the external service
     discharges the obligation to update the private representation. *)
  Theorem logging_link :
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ key f xs w, choose f xs w = PythonFrame key ->
       stack_frame_ready (replace_calls api (call high)) bodies high γ heap extra key f xs w) ->
    ⊢ call_spec low runtime (root γ) (stack_call p δ).
  Proof.
    intros Hunary Hready.
    iApply (link_native_stack low python service δ _ _).
    - apply executed_echo. intros f xs v k Hsel. exact (Hunary f xs v.1 k Hsel).
    - apply executed_relay. intros f xs v k Hsel. exact (Hunary f xs v.1 k Hsel).
    - by iApply graph_copy_reference.
    - iIntros "!>" (key) "Hcalls".
      iApply (python_frame_open _ bodies native low γ graph resources key δ with "Hcalls").
      intros f xs v Hsel.
      eapply (stack_frame_product api bodies high γ heap extra _ _ (λ _, True) private).
      + done.
      + apply logging_projects.
      + done.
      + by apply Hready.
    - by iApply logging_external.
  Qed.
End Link.
