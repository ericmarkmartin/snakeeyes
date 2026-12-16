From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Methods Interop ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP HandlerAssets ManagerAssets
  Phases PhaseWP PhaseRuns ManagerJobs StatementSlots WithTailRuns WithTailWP JobFrameWP.

Lemma capture_roots_live `{Countable Id} (heap : object_heap Id) f d fixed xs :
  heap_closed heap -> object_at heap f d -> extra_edges d = fixed ++ xs ->
  Forall (live heap) (fixed ++ xs).
Proof.
  intros Hclosed Hd <-. apply Forall_forall. intros x Hx.
  apply (proj1 (Hclosed _ _ Hd)). by right; right; left.
Qed.

(* Statements can replace argument slots before returning. Keep the
   caller's loans separate from the local vector, even if several
   positions or captured inputs have the same identity. *)
Section Frame.
  Context {W Frame Native : Type} `{Countable Id}.
  Local Notation state := (W * option Id)%type.
  Local Notation result := (local_result Id Id Id).
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable code : Frame -> Id -> list Id -> sequential_job state result.
  Variable inputs : Frame -> Id -> list Id -> list Id.
  Definition statement_frame_jobs (key : Frame) f xs := code key f (inputs key f xs).
  Definition statement_reply (r : result) := r.2.

  Variable key : Frame.
  Variable fixed : Id -> list Id.
  Variable scope : Id -> list Id -> handler_stack Id.
  Variable action : Id -> local_effect W Id Id Id.
  Variable heap : W -> object_heap Id.

  Context `{!objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !invGS Σ, !ghost_varG Σ state}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable extra : W -> iProp Σ.
  Variable valid : W -> Prop.
  Local Notation rt := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation local η s := (managed_runtime γ η δ heap extra s).
  Local Notation locals f xs := (inputs key f xs).
  Local Notation refs := (list_roots γ).

  Hypothesis Hvalid : ∀ w, extra w -∗ ⌜valid w⌝ ∗ extra w.
  Hypothesis Hroots : ∀ f xs w, choose f xs w = PythonFrame key -> valid w ->
    Forall (live (heap w)) (fixed f ++ locals f xs ++ handled_ids (scope f xs)).
  Hypothesis Hruns : ∀ f xs w, choose f xs w = PythonFrame key -> valid w ->
    job_effect (statement_frame_jobs key f xs) w None (action f (locals f xs) w) local_pending.
  Hypothesis Hbody : ∀ f xs w, choose f xs w = PythonFrame key -> valid w ->
    ∀ η, ⊢ statement_spec (local η (scope f xs)) (root γ) (refs (fixed f))
      δ (action f) (code key f) (locals f xs) w.

  (* The handler view is indexed by the chosen invocation. Entry
     acquires one root per occurrence in the initial layout. Exit
     releases the actual final layout, leaving the result root or
     pending error with the caller. Neither release runs a finalizer. *)
  Theorem statement_task :
    ⊢ task_spec choose statement_frame_jobs statement_reply key δ rt (root γ).
  Proof.
    iIntros "!>" (f xs w Hsel) "Hf Hargs [Ht [Hg Hex]]".
    iDestruct (Hvalid with "Hex") as "[%Hv Hex]".
    iApply sequential_update.
    iMod (loan_arguments γ _ _ _ (Hroots _ _ _ Hsel Hv) with "Hg") as "[Hg Hr]".
    iEval (rewrite /positional_refs !big_sepL_app) in "Hr". iDestruct "Hr" as "(Hfixed & Hlocals & Hheld)".
    iMod (scope_control (scope f xs)) as (η) "Hscope".
    iAssert (scope_assets γ η (scope f xs)) with "[Hscope Hheld]" as "Hscope".
    { rewrite /scope_assets scope_refs. by iFrame. }
    iModIntro.
    iPoseProof (Hbody _ _ _ Hsel Hv η with "Hfixed Hlocals [$Ht $Hg $Hex $Hscope]") as "Hrun".
    iApply (sequential_wand with "Hrun").
    iIntros ([ys reply]) "H". iDestruct "H" as (u Hact) "(Hfixed & Hys & Hreply & Hstate)".
    iDestruct "Hstate" as "[[Ht [Hg Hex]] [_ Hheld]]".
    iEval (rewrite scope_refs) in "Hheld".
    iMod (return_arguments γ _ _ (fixed f ++ ys ++ handled_ids (scope f xs))
      with "Hg [Hfixed Hys Hheld]") as "Hg".
    { rewrite /positional_refs !big_sepL_app. by iFrame. }
    iModIntro. iExists u. iSplit.
    { iPureIntro. apply (Hruns _ _ _ Hsel Hv). by exists u. }
    iFrame "Hf Hargs Ht Hg Hex". by destruct reply.
  Qed.
End Frame.
