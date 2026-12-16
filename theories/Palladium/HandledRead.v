From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Errors State ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Reference ExceptionStack State.
From SnakeEyes.Palladium Require Import Language Binding HandlerAssets SequentialWP
  Phases PhaseWP PhaseRuns PrimitiveJob StageJob.

(* The state getter returns an optional reference even with an
   unrelated exception pending. Mapping an empty result to Python
   None is a separate operation that needs a reference of its own. *)
Section Interface.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable scope : W -> handler_stack Id.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable entry : binding Σ unit (option Id).

  Definition optional_identity (expected got : option Id) :=
    (⌜got = expected⌝ ∗ indicator_root γ id expected)%I.

  Definition read_handled_spec :=
    (□ ∀ w err, runtime w err -∗ run entry tt (λ x,
      optional_identity (visible_handler (scope w)) x ∗ runtime w err))%I.

  Lemma read_handled_state (model : state_model W Id Id) :
    (∀ w, instance (exceptions (errors model)) <$> handled (exceptions (errors model)) w =
      visible_handler (scope w)) ->
    get_handled_spec model runtime optional_identity entry ⊣⊢ read_handled_spec.
  Proof.
    intros Hview. rewrite /get_handled_spec /read_handled_spec.
    f_equiv. f_equiv. intros w. by rewrite Hview.
  Qed.
End Interface.

Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id)}.
  Variable γ : object_names.
  Variable scope : W -> handler_stack Id.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  Definition read_resources w err :=
    ((∃ η, scope_assets γ η (scope w)) ∗ extra w err)%I.
  Local Notation core := (graph_runtime heap γ id extra).

  Definition lend_handler t (P : iProp Σ) :=
    (∃ η, scope_assets γ η t ∗ (scope_assets γ η t -∗ P))%I.

  Lemma load_handlers w :
    list_roots γ (handled_ids (scope w)) -∗ extra w None ==∗ read_resources w None.
  Proof.
    iIntros "Hr $". iMod (scope_control (scope w)) as (η) "Hs".
    iModIntro. iExists η. rewrite /scope_assets scope_refs. by iFrame.
  Qed.

  Lemma read_scope_root w err :
    (extra w err -∗ lend_handler (scope w) (extra w err)) ->
    core w err ==∗ indicator_root γ id (visible_handler (scope w)) ∗ core w err.
  Proof.
    iIntros (Hopen) "[Hg Hextra]". iDestruct (Hopen with "Hextra") as (η) "[Hs Hclose]".
    iMod (copy_handled γ id η (heap w) (scope w) err with "[$Hg $Hs]") as "[[Hg Hs] $]".
    iModIntro. iFrame "Hg". by iApply "Hclose".
  Qed.

  Lemma default_reference w err none opt :
    live (heap w) none ->
    indicator_root γ id opt -∗ core w err ==∗ root γ (default none opt) ∗ core w err.
  Proof.
    iIntros (Hnone) "Hx [Hg He]". destruct opt as [x|].
    - by iFrame.
    - iMod (graph_acquire _ _ _ _ _ Hnone with "Hg") as "[Hg $]". by iFrame.
  Qed.
End Graph.

Section Job.
  Context {W Id : Type}.
  Variable scope : W -> handler_stack Id.
  Local Notation state := (machine_state W Id).

  Definition read_current (σ : state) (x : option Id) (τ : state) :=
    x = visible_handler (scope σ.1) ∧ τ = σ.
  Definition read_current_job := primitive_job read_current.

  Lemma read_current_run w err x τ :
    job_finishes read_current_job (w,err) x τ <->
      x = visible_handler (scope w) ∧ τ = (w,err).
  Proof. apply primitive_run. Qed.
End Job.

Section Proof.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable scope : W -> handler_stack Id.
  Variable heap : W -> object_heap Id.

  Local Notation token := (ghost_var δ (1/2) (A:=machine_state W Id)).

  Section Stack.
  Variable extra : W -> option Id -> iProp Σ.
  (* A read-only implementation accounts for the physical state.
     The graph proof copies the live handled root once, including
     when its identity happens to equal the pending exception. *)
  Theorem read_stack_wp (reader : sequential_job (machine_state W Id) (option Id))
      (valid : W -> Prop) :
    (∀ w err, extra w err -∗ ⌜valid w⌝ ∗ extra w err) ->
    (∀ w err, extra w err -∗ lend_handler γ (scope w) (extra w err)) ->
    (∀ w err Φ, valid w -> token (w,err) -∗
       (token (w,err) -∗ Φ (visible_handler (scope w))) -∗ job_wp δ reader Φ) ->
    ⊢ read_handled_spec γ scope (physical δ (graph_runtime heap γ id extra)) (job_binding δ (λ _,reader)).
  Proof.
    intros Hvalid Hopen Hwp. iIntros "!>" (w err) "[Ht [Hg He]]".
    iDestruct (Hvalid with "He") as "[%Hv He]".
    iApply sequential_update.
    iMod (read_scope_root γ scope heap extra w err (Hopen w err) with "[$Hg $He]") as "[Hx Hw]".
    iModIntro. iApply (Hwp w err _ Hv with "Ht"). iIntros "Ht". iFrame. done.
  Qed.

  End Stack.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id (read_resources γ scope extra)).

  Theorem read_handled_wp (reader : sequential_job (machine_state W Id) (option Id))
      (valid : W -> Prop) :
    (∀ w err, extra w err -∗ ⌜valid w⌝ ∗ extra w err) ->
    (∀ w err Φ, valid w -> token (w,err) -∗
       (token (w,err) -∗ Φ (visible_handler (scope w))) -∗ job_wp δ reader Φ) ->
    ⊢ read_handled_spec γ scope (physical δ core) (job_binding δ (λ _,reader)).
  Proof.
    intros Hvalid Hwp. apply (read_stack_wp _ reader valid); last done.
    - intros w err. iIntros "[Hs He]". iDestruct (Hvalid with "He") as "[$ He]". by iFrame.
    - intros w err. iIntros "[Hs He]". iDestruct "Hs" as (η) "Hs".
      iExists η. iFrame. iIntros "Hs". by iExists η.
  Qed.

  Theorem read_current_wp :
    ⊢ read_handled_spec γ scope (physical δ core) (job_binding δ (λ _,read_current_job scope)).
  Proof.
    apply (read_handled_wp _ (λ _,True)); first by intros w err; iIntros "$".
    intros w err Φ _. iIntros "Ht H".
    iApply (wp_primitive _ _ (w,err) with "Ht").
    { by exists (visible_handler (scope w)),(w,err). }
    iIntros (x τ [-> ->]) "Ht".
    iModIntro. by iApply "H".
  Qed.
End Proof.
