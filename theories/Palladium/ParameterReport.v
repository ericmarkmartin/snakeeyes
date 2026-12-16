From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Interop NativeExamples
  CallStack Participants NativeStack NativeStackRuns CallExecution.
From SnakeEyes.Iris Require Import Ownership Size.
From SnakeEyes.Palladium Require Import Language Binding StackWP ParticipantWP StackProgram
  StackRuns ParameterPlan ParameterCall ParameterOwnership ParameterStack.

(* An abstract reporting service with an existing error object. Use
   the external operation directly, even if the same callable would
   accept an empty argument list. No dispatch to its body occurs. *)
Definition reserved_report {W Id} (err : Id) (_ : call_packet Id) (w : W) e u :=
  e = err ∧ u = w.
Definition report_code {Id C K} (q : call_packet Id) :
    control Id Id (C + native_code Id Id) (K + unit) :=
  Executing (inr (ExternalBody (packet_function q) [])) [].

Section Error.
  Context {W Frame C K : Type} `{Countable Id}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable python : participant W Id Id Frame C K.
  Variable err : Id.
  Local Notation native := (callbacks (W:=W) (reject_call err)).
  Local Notation p := (mixed choose python native).

  Lemma report_code_execution q w out u :
    stack_terminates p (report_code q) (w,None) out u <->
      reject (reserved_report err q) w out u.
  Proof.
    rewrite stack_termination. split.
    - intros (r & t & Hrun & -> & ->).
      apply (native_external_run choose python (reject_call err)
        (packet_function q) [] w) in Hrun as [-> ->]. by exists err.
    - intros (e & -> & -> & ->). exists (Raised err),w. split; last done.
      by apply (native_external_run choose python (reject_call err) (packet_function q) [] w).
  Qed.

  Context `{!objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Variable tm : text_model W Id Id.
  Variable declaration : W -> Id -> parameter_layout -> list Id -> Prop.
  Local Notation shared := (physical δ (graph_runtime heap γ id extra)).

  Theorem reserve_argument_error :
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    ⊢ report_spec shared (root γ) tm declaration (reserved_report err)
      (report_entry p report_code δ).
  Proof.
    intros Hlive Hraise. iIntros "!>" (q w _) "Hq [Ht [Hgraph He]]".
    iApply (wp_native_step choose python native δ _ [] (w,None) with "Ht").
    { exists (Respond (Raised err)),w. by apply ExternalStep. }
    iIntros (act u Hstep) "Ht".
    change (step_callback (reject_call err) (ExternalBody (packet_function q) [])
      (w,None) act u) in Hstep.
    inversion Hstep as [| | |f xs v r after [-> ->]]; subst.
    iDestruct "Hgraph" as (rs) "[Hs _]".
    iMod (root_acquire _ _ _ err (Hlive u) with "Hs") as "[Hs Herr]".
    iMod (Hraise with "He") as "He". iModIntro.
    iApply (wp_finish p δ u (Raised err) with "Ht"). iIntros "Ht".
    iFrame "Hq". iExists u. iFrame "He Ht". iSplit; first done. iExists _. by iFrame.
  Qed.
End Error.
