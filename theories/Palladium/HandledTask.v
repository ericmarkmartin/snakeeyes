From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Errors State ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Reference ExceptionStack State.
From SnakeEyes.Palladium Require Import Language Binding HandlerAssets SequentialWP
  Phases PhaseWP PhaseRuns PrimitiveJob StageJob.
From SnakeEyes.Runtime Require Import Interop.
From SnakeEyes.Iris Require Import Methods Interop.
From SnakeEyes.Palladium Require Import Pending JobFrameWP ExpressionTransition HandledRead.

(* Known reader and unsupported or rebound callables have separate
   destinations. Evidence of the selected entry comes from the
   enclosing registry after argument evaluation. *)
Section Jobs.
  Context {W Id : Type}.
  Local Notation state := (machine_state W Id).
  Variable reader : sequential_job state (option Id).
  Variable none : Id.
  Variable other : Id -> list Id -> api_result Id Id.

  Definition optional_as_object (x : option Id) : api_result Id Id := Returned (default none x).
  Definition answer_step (reply : api_result Id Id) (σ : state) out τ :=
    out = reply ∧ τ = (σ.1,pending reply).

  Definition handled_job (key : option unit) f xs :=
    match key with
    | Some _ => map_job reader optional_as_object
    | None => primitive_job (answer_step (other f xs))
    end.

  Lemma handled_finishes f xs w r u :
    job_finishes (handled_job (Some tt) f xs) (w,None) r (u,pending r) <->
      ∃ x, job_finishes reader (w,None) x (u,None) ∧ r = optional_as_object x.
  Proof.
    rewrite /handled_job map_finishes. split.
    - by intros (x & Hrun & ->); exists x.
    - intros (x & Hrun & ->). by exists x.
  Qed.

  Lemma other_finishes f xs w r u :
    job_finishes (handled_job None f xs) (w,None) r (u,pending r) <->
      r = other f xs ∧ u = w.
  Proof. rewrite /handled_job primitive_run /answer_step. cbn [fst]. naive_solver. Qed.
End Jobs.

Section Labeled.
  Context {W Frame Label : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable choose : Id -> list Id -> W -> destination Frame Label.
  Variable scope : W -> handler_stack Id.
  Variable reader : sequential_job (machine_state W Id) (option Id).
  Variable none : Id.
  Variable other : Id -> list Id -> api_result Id Id.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable valid : W -> Prop.
  Local Notation rest := (λ (v : W) (_ : option Id),extra v).
  Local Notation core := (graph_runtime heap γ id rest).
  Local Notation getter := (job_binding δ (λ _ : unit,reader)).
  Variable jobs : option Label -> Id -> list Id ->
    sequential_job (machine_state W Id) (api_result Id Id).

  Hypothesis Hvalid : ∀ w, extra w -∗ ⌜valid w⌝ ∗ extra w.
  Hypothesis Hnone : ∀ w, live (heap w) none.
  Hypothesis Hread : ∀ w, valid w ->
    job_finishes reader (w,None) (visible_handler (scope w)) (w,None).
  Hypothesis Hother : ∀ f xs w, choose f xs w = OtherEntry -> live (heap w) (exit_identity (other f xs)).

  Theorem handled_selected_spec key :
    (∀ k f xs w, choose f xs w = NativeEntry k -> jobs (Some k) f xs = map_job reader (optional_as_object none)) ->
    (∀ f xs w, choose f xs w = OtherEntry -> jobs None f xs = primitive_job (answer_step (other f xs))) ->
    read_handled_spec γ scope (physical δ core) getter -∗
    native_task_spec choose jobs id key δ core (root γ).
  Proof.
    intros Hget Helse. iIntros "#Hget !>" (f xs w Hsel) "Hf Hargs [Ht [Hg He]]".
    rewrite /task_post.
    destruct key as [k|].
    - rewrite (Hget k f xs w Hsel). iDestruct (Hvalid with "He") as "[%Hv He]".
      iApply wp_map_job.
      iPoseProof ("Hget" $! w None with "[$Ht $Hg $He]") as "Hread".
      iApply (sequential_wand with "Hread"). iIntros (x) "[[-> Hx] [Ht Hw]]".
      iMod (default_reference _ _ _ _ _ none _ (Hnone w) with "Hx Hw") as "[Hresult Hw]".
      iModIntro. iExists w. iSplit.
      + iPureIntro. apply map_finishes. exists (visible_handler (scope w)).
        split; [by apply Hread|done].
      + by iFrame.
    - rewrite (Helse f xs w Hsel). iApply (wp_primitive _ _ (w,None) with "Ht").
      { by exists (other f xs),(w,pending (other f xs)). }
      iIntros (r u [-> ->]) "Ht".
      iMod (graph_acquire _ _ _ _ _ (Hother _ _ _ Hsel) with "Hg") as "[Hg Hresult]".
      iModIntro. iModIntro. iExists w. iSplit.
      + iPureIntro. by apply primitive_run.
      + iFrame "Hf Hargs Ht". destruct (other f xs) as [x|e].
        * iFrame.
        * rewrite /graph_runtime (indicator_transfer _ _ _ (Some e)). by iFrame.
  Qed.

End Labeled.

Section Read.
  Context {W Frame : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable choose : Id -> list Id -> W -> destination Frame unit.
  Variable scope : W -> handler_stack Id.
  Variable reader : sequential_job (machine_state W Id) (option Id).
  Variable none : Id.
  Variable other : Id -> list Id -> api_result Id Id.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable valid : W -> Prop.
  Local Notation rest := (read_resources γ scope (λ v _,extra v)).
  Local Notation core := (graph_runtime heap γ id rest).
  Local Notation getter := (job_binding δ (λ _ : unit,reader)).
  Local Notation jobs := (handled_job reader none other).

  Hypothesis Hvalid : ∀ w, extra w -∗ ⌜valid w⌝ ∗ extra w.
  Hypothesis Hnone : ∀ w, live (heap w) none.
  Hypothesis Hread : ∀ w, valid w ->
    job_finishes reader (w,None) (visible_handler (scope w)) (w,None).
  Hypothesis Hother : ∀ f xs w, choose f xs w = OtherEntry -> live (heap w) (exit_identity (other f xs)).

  Theorem handled_task_spec key :
    read_handled_spec γ scope (physical δ core) getter -∗
    native_task_spec choose jobs id key δ core (root γ).
  Proof.
    have Hvalid' : ∀ v, rest v None -∗ ⌜valid v⌝ ∗ rest v None.
    { intros v. iIntros "[Hs He]". iDestruct (Hvalid with "He") as "[$ He]". by iFrame. }
    iIntros "#Hget".
    iApply (handled_selected_spec choose scope reader none other γ δ heap (λ v,rest v None)
      valid jobs Hvalid' Hnone Hread Hother key with "Hget").
    - by intros [].
    - done.
  Qed.
End Read.
