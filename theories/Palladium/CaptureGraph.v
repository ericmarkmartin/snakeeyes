From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields.
From SnakeEyes.Iris Require Import Contract Ownership Reference ExceptionFields.
From SnakeEyes.Palladium Require Import Language SequentialWP Phases PhaseWP
  PrimitiveJob HandledRead CaptureReport.

(* The binding may change its private state on a read, while the public
   graph, pending indicator and caller assets remain unchanged. *)
Section Graph.
  Context {W S : Type} `{Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state S Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable project : S -> W.
  Variable allowed : S -> Prop.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation token := (ghost_var δ (1/2) (A:=machine_state S Id)).

  Definition report_runtime (w : W) (err : option Id) :=
    (∃ s, ⌜project s = w ∧ allowed s⌝ ∗ token (s,err) ∗
      graph_state γ id (heap w) err ∗ extra w)%I.

  Theorem take_indicator_wp :
    ⊢ take_spec report_runtime (optional_identity γ) (job_binding δ (λ _,take_job)).
  Proof.
    iIntros "!>" (w err) "Hw".
    iDestruct "Hw" as (s Hs) "(Ht & Hg & He)".
    iApply (wp_primitive _ _ (s,err) with "Ht").
    { by exists err,(s,None). }
    iIntros (v τ [-> ->]) "Ht".
    iEval (rewrite indicator_transfer) in "Hg". iDestruct "Hg" as "[Herr Hg]".
    iModIntro. iSplitL "Herr"; first by iFrame.
    iExists s. by iFrame.
  Qed.

  Variable model : field_model W Id Id.
  Variable key : field.
  Variable getter : Id -> sequential_job (machine_state S Id) (option Id).

  Definition field_live := ∀ w x e y,
    instance_of (view model) w x = Some e ->
    stored model key w e = Some y -> live (heap w) y.

  Definition reads_field := ∀ x e s err Φ,
    allowed s -> instance_of (view model) (project s) x = Some e ->
    token (s,err) -∗
    (∀ u, ⌜project u = project s ∧ allowed u⌝ -∗ token (u,err) -∗
      Φ (stored model key (project s) e)) -∗ job_wp δ (getter x) Φ.

  Lemma copy_field w x e err :
    field_live -> instance_of (view model) w x = Some e ->
    graph_state γ id (heap w) err ==∗
      graph_state γ id (heap w) err ∗ indicator_root γ id (stored model key w e).
  Proof.
    iIntros (Hlive Hx) "Hg".
    destruct (stored model key w e) as [y|] eqn:Hy; last by iFrame.
    iApply (graph_acquire _ _ _ _ y (Hlive _ _ _ _ Hx Hy) with "Hg").
  Qed.

  Theorem graph_field_wp :
    field_live -> reads_field ->
    ⊢ getter_spec model report_runtime (field_receiver γ) (optional_identity γ)
      key (job_binding δ getter).
  Proof.
    intros Hlive Hread. iIntros "!>" (p x e w err) "%Hx [-> Hx] Hw".
    iDestruct "Hw" as (s [<- Hs]) "(Ht & Hg & He)".
    iApply sequential_update.
    iMod (copy_field _ _ _ _ Hlive Hx with "Hg") as "[Hg Hy]".
    iModIntro. iApply (Hread _ _ _ _ _ Hs Hx with "Ht").
    iIntros (u Hu) "Ht". iSplitL "Hx"; first by iFrame.
    iSplitL "Hy"; first by iFrame. iExists u. by iFrame.
  Qed.
End Graph.
