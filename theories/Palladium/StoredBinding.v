From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionFrame
  Block Flow FlowCompiler StatementSlots StatementRaise CatchDecision NestedCatch NestedCatchRuns
  Phases SequentialWP WithTailWP StoredBlock StoredRelease StoredExecution.

(* The caller keeps a separate root for each pin. No assumption about
   the number of additional references is made. The actual statement
   proof still supplies ownership and progress at each callback. *)
Section Binding.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable b : local_block Name Id.
  Variable omit : list Name.
  Variable release : release_action W Id.
  Variable boolean : Id -> option bool.
  Local Notation table := (body_pool (returning b)).
  Local Notation names := (formals (returning b)).
  Local Notation source := (evaluate_routine (api s) boolean).
  Local Notation compact := (store_block omit b).
  Local Notation result out := (tagged_exit ObjectValue out.2).
  Local Notation body := (suite_effect api model table missing policy s names compact).
  Definition confirms_flow : local_effect W Id Id Id :=
    λ xs w out t, block_releases api s b omit release xs w out t ∧
      source Possible (Flow.from_block b) xs w (λ r u, r = result out ∧ u = t) ∧
      ∀ post, source Required (Flow.from_block b) xs w post -> post (result out) t.

  Variable xs : list Id.
  Variable w : W.
  Variable code : Suite.code.
  Variable pins : list Id.
  Hypothesis Hcheck : lower_suite table names (length xs) compact = Some code.
  Hypothesis Hsilent : silent_for pins release.
  Hypothesis Hpins : block_pins api model missing policy s b omit pins xs w.

  Theorem compact_refines out t : body xs w out t -> confirms_flow xs w out t.
  Proof.
    intros Hrun. split.
    - exact (proj2 (release_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsilent Hpins out t) Hrun).
    - split.
      + rewrite straight_preserves
          (block_stored api model missing policy s b omit code Possible xs w _ Hcheck).
        by exists out,t.
      + intros post. rewrite straight_preserves
          (block_stored api model missing policy s b omit code Required xs w _ Hcheck).
        intros [_ Hall]. by apply Hall.
  Qed.

  Context {State : Type} `{!objectsG Σ Id, !invGS Σ, !ghost_varG Σ State}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Variable job : list Id -> sequential_job State (local_result Id Id Id).

  Theorem wp_stored :
    statement_spec runtime (root γ) fixed δ body job xs w -∗
    statement_spec runtime (root γ) (fixed ∗ list_roots γ pins) δ confirms_flow job xs w.
  Proof.
    iIntros "Hjob [Hfixed Hpins] Hxs Hw".
    iApply (sequential_wand with "(Hjob Hfixed Hxs Hw)").
    iIntros (out) "H". iDestruct "H" as (t Hstep) "(Hf & Hys & Hout & Hrt)".
    iExists t. iFrame. by iPureIntro; apply compact_refines.
  Qed.
End Binding.
