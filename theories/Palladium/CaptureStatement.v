From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields Result Effects
  ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Reference ExceptionFields ContextManager.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP ExpressionTransition
  HandlerAssets Phases PhaseWP StageJob ManagerAssets StatementSlots WithTailRuns
  WithTailWP CaptureReport CaptureGraph.

Definition reported_result Id := (local_result Id Id Id * (option Id * option Id))%type.
Definition report_output {Id} (out : reported_result Id) : api_result (completion Id) Id :=
  Returned (Completed (exit_identity out.1.2)).
Definition report_slots {Id} (fixed : list Id) (out : reported_result Id) :=
  fixed ++ out.1.1 ++ option_list out.2.2.

(* A complete statement case supplies an action, including any graph
   changes during recovery. The continuation sees exactly the resulting
   public world. Its binding may still change private state, for instance
   by allocating a temporary pointer slot and retiring it. *)
Section Proof.
  Context {W S : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state S Id)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable scope : handler_stack Id.
  Variable project : S -> W.
  Variable allowed : S -> Prop.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable resources : S -> iProp Σ.
  Variable model : field_model W Id Id.
  Variable key : field.
  Variable getter : Id -> sequential_job (machine_state S Id) (option Id).
  Local Notation rt := (managed_runtime γ η δ (λ s,heap (project s)) resources scope).
  Local Notation assets := (λ w, (extra w ∗ scope_assets γ η scope)%I).
  Local Notation visible := (report_runtime γ δ project allowed heap assets).
  Local Notation roots := (list_roots γ).
  Local Notation outcome := (local_result Id Id Id).

  Variable fixed xs : list Id.
  Variable start : S.
  Variable work : list Id -> sequential_job (machine_state S Id) outcome.
  Variable action : local_effect S Id Id Id.
  Variable answer : outcome.
  Variable after : W.
  Local Notation packet := (capture_packet model key after (local_pending answer)).
  Definition reported out s :=
    out = (answer,packet) ∧ project s = after ∧ allowed s.

  Theorem observe_statement_wp :
    (∀ r u, action xs start r u -> r = answer ∧ project u = after ∧ allowed u) ->
    (∀ e, local_pending answer = Some e -> instance_of (view model) after e = Some e) ->
    (∀ u, allowed u -> resources u ⊣⊢ extra (project u)) ->
    field_live heap model key ->
    reads_field δ project allowed model key getter ->
    statement_spec rt (root γ) (roots fixed) δ action work xs start -∗
    roots (fixed ++ xs) -∗ rt start None -∗
    job_wp δ (observe_job getter (work xs)) (λ r, ∃ u,
      ⌜reported r u⌝ ∗ roots (report_slots fixed r) ∗
      completion_resources (root γ) (report_output r) ∗ rt u (pending (report_output r))).
  Proof.
    iIntros (Haction Hinstance Hresources Hlive Hread) "Hwork Hargs Hw".
    iEval (rewrite list_roots_app) in "Hargs". iDestruct "Hargs" as "[Hf Hxs]".
    iApply wp_bind_job. iPoseProof ("Hwork" with "Hf Hxs Hw") as "H".
    iApply (sequential_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (s Hr) "(Hf & Hys & Hret & (Ht & Hg & Hextra) & Hscope)".
    destruct (Haction _ _ Hr) as [-> [Hs Hallow]].
    iEval (rewrite (Hresources s Hallow)) in "Hextra".
    iAssert (visible after (local_pending answer)) with "[Ht Hg Hextra Hscope]" as "Hv".
    { iExists s. rewrite -Hs. by iFrame. }
    iApply wp_map_job.
    iPoseProof (wp_capture γ δ model key visible getter after _ Hinstance
      with "[] [] Hv") as "H".
    { iApply take_indicator_wp. }
    { by iApply graph_field_wp. }
    iApply (sequential_wand with "H"). iIntros (p) "(-> & He & Hx & Hv)".
    iDestruct "Hv" as (u [Hu Hvalid]) "(Ht & Hg & Hextra & Hscope)".
    iExists u. iSplit; first done. iSplitL "Hf Hys Hx".
    { rewrite /report_slots !list_roots_app. iFrame "Hf Hys".
      destruct packet as [err ctx]. simpl. destruct ctx; by rewrite /list_roots ?big_sepL_singleton ?big_sepL_nil. }
    iSplitL "He Hret".
    { by destruct answer as [ys [x|e]]; iFrame. }
    rewrite /managed_runtime /physical /graph_runtime (Hresources u Hvalid) Hu. by iFrame.
  Qed.
End Proof.
