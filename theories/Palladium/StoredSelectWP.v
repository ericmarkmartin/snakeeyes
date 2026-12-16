From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionFrame
  Block Flow FlowCompiler StatementSlots StatementRaise CatchDecision NestedCatch NestedCatchRuns
  Phases SequentialWP WithTailWP StoredBlock StoredRelease StoredExecution StoredBinding StoredForward StoredScan StoredSelect.

(* The proof of the statement implementation is independent of the
   forwarding analysis. The checker supplies the missing link from an
   implementation of that particular suite to the lexical routine. *)
Section Chosen.
  Context `{EqDecision Name} {W Slot State : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable b : local_block Name Id.
  Variable omit : list Name.
  Variable entries : Forwarding.rules (Id:=Id).
  Variable pins : list Id.
  Variable release : release_action W Id.
  Variable boolean : Id -> option bool.
  Local Notation table := (body_pool (returning b)).
  Local Notation names := (formals (returning b)).
  Local Notation compact := (store_block omit b).
  Local Notation body := (suite_effect api model table missing policy s names compact).
  Context `{!objectsG Σ Id, !invGS Σ, !ghost_varG Σ State}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Variable job : Suite.code -> list Id -> sequential_job State (local_result Id Id Id).

  Theorem wp_chosen_slots {Q} (probe : rhs_prediction Q Id) rel q code xs w :
    choose_storage b omit probe pins xs q = Some (StoreSlots code) ->
    sound_prediction b probe api s rel -> rel q w -> silent_for pins release ->
    statement_spec runtime (root γ) fixed δ body (job code) xs w -∗
    statement_spec runtime (root γ) (fixed ∗ list_roots γ pins) δ
      (confirms_flow api s b omit release boolean) (job code) xs w.
  Proof.
    intros Hplan Hvalid Hrel Hquiet.
    destruct (chosen_slots b omit probe pins xs q api model missing policy s rel
      code w Hvalid Hrel Hplan) as [Hcheck Hpins].
    exact (wp_stored api model missing policy s b omit release boolean xs w code pins
      Hcheck Hquiet Hpins γ δ runtime fixed (job code)).
  Qed.

  Theorem wp_selected_slots code xs w :
    select_storage b omit entries pins xs = Some (StoreSlots code) ->
    Forwarding.runtime_fact entries (api s) -> silent_for pins release ->
    statement_spec runtime (root γ) fixed δ body (job code) xs w -∗
    statement_spec runtime (root γ) (fixed ∗ list_roots γ pins) δ
      (confirms_flow api s b omit release boolean) (job code) xs w.
  Proof.
    intros Hplan Hvalid Hquiet.
    destruct (selected_slots b omit entries pins xs api model missing policy s code Hvalid Hplan)
      as [Hcheck Hpins].
    exact (wp_stored api model missing policy s b omit release boolean xs w code pins
      Hcheck Hquiet (Hpins w) γ δ runtime fixed (job code)).
  Qed.
End Chosen.
