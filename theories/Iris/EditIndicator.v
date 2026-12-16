From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GraphEdit Exception.
From SnakeEyes.Iris Require Import Contract Argument Ownership OperatorPhase
  Reference Indicator OptionalObject GraphTransition GraphEdit StorageRead Realization RealizeEffects.

(* Reference-moving operations on the exception indicator embedded in
   edit_state. The old exception can mutate the object graph on release.
   The replacement is already installed during that release. *)
Section Indicator.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation held := (accepted_ref (root γ)).
  Local Notation step := (edit_step γ heap η).
  Local Notation ignore := (λ _, @None Id).

  Definition reference (err v : option Id) : iProp Σ := (⌜v = err⌝ ∗ held err)%I.
  Definition take : binding Σ unit (option Id) :=
    step (λ _ w err, (err,w,None)) ignore id.

  Lemma take_ok : ⊢ take_spec current reference take.
  Proof.
    iIntros "!>" (w err) "Hw". iDestruct (edit_pending with "Hw") as %He.
    iApply (run_edit γ heap η (λ _ w err, (err,w,None)) ignore id tt w err _
      with "Hw []"); [apply SameGraph|done|done|done|]. by iIntros "$ H"; iFrame.
  Qed.
  Lemma realize_take : realizable take.
  Proof. apply realize_edit. Qed.

  Definition exception_type w e :=
    match heap w !! e with Some (Some d) => class_id d | _ => e end.
  Definition store (state : W * option Id) (_ : unit) := current state.1 state.2.
  Definition probe : binding Σ unit (option Id) :=
    storage_read store (λ state _, Some (option_map (exception_type state.1) state.2)).

  Lemma pending_class w e :
    current w (Some e) -∗
    ⌜exists d, object_at (heap w) e d /\ exception_type w e = class_id d⌝.
  Proof.
    iIntros "Hw". iDestruct (edit_pending with "Hw") as %Hlive. iPureIntro.
    destruct Hlive as [d Hd]. exists d. split; first done.
    unfold object_at in Hd. by rewrite /exception_type Hd.
  Qed.
  Lemma probe_ok : ⊢ occurred_spec current exception_type (@eq (option Id)) probe.
  Proof.
    iIntros "!>" (w err) "Hw".
    iApply (run_storage_read store (λ state _, Some (option_map (exception_type state.1) state.2))
      (w,err) tt tt (option_map (exception_type w) err) with "Hw"); first done.
    by iIntros "$".
  Qed.
  Lemma realize_probe : realizable probe.
  Proof. apply realize_storage_read. Qed.

  Definition test (v : option Id) flag : iProp Σ := ⌜present v = flag⌝%I.
  Lemma test_ok : ⊢ indicator_spec current test probe.
  Proof.
    iPoseProof probe_ok as "#Hprobe". iIntros "!>" (w err) "Hw".
    iApply (run_wand with "(Hprobe Hw)"). iIntros (v) "[%Hv $]".
    iPureIntro. unfold observed in Hv. rewrite Hv. by destruct err.
  Qed.

  Variable retire : option Id -> Id -> W -> W.
  Definition release next old w after := after = retire next old w.
  Definition finish next (old : option Id) w :=
    match old with Some e => retire next e w | None => w end.
  Definition put : binding Σ (option Id) unit :=
    step (λ next w old, (tt,finish next old w,next)) id ignore.
  Definition clear := reindex_binding put (λ _ : unit, None).

  Lemma realize_put : realizable put.
  Proof. apply realize_edit. Qed.
  Lemma realize_clear : realizable clear.
  Proof. apply realize_reindex. exact realize_put. Qed.

  Hypothesis valid : forall next e w, live (heap w) e ->
    graph_edit (heap w) (heap (retire next e w)).

  Lemma put_ok : ⊢ replace_spec current reference release put.
  Proof.
    iIntros "!>" (w old next v) "[-> Hnext] Hw".
    iDestruct (edit_pending with "Hw") as %Hold.
    have Hedit : graph_edit (heap w) (heap (finish next old w)).
    { destruct old as [e|]; [by apply valid|apply SameGraph]. }
    iAssert (⌜available (heap (finish next old w)) next⌝)%I as %Hnext.
    { destruct next as [e|]; last done.
      iDestruct (edit_root with "Hw Hnext") as %He. iPureIntro.
      exact (edit_live _ _ Hedit e He). }
    iApply (run_edit γ heap η (λ next w old, (tt,finish next old w,next)) id ignore
      next w old _ with "Hw Hnext"); [done|done|done|].
    iIntros "Hw _". iExists (finish next old w). iFrame. by destruct old.
  Qed.
  Lemma clear_ok : ⊢ clear_spec current (release None) clear.
  Proof.
    iPoseProof put_ok as "#Hput". iIntros "!>" (w old) "Hw".
    by iApply ("Hput" $! w old None None with "[] Hw").
  Qed.
End Indicator.
