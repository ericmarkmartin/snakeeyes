From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields Result Effects
  ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList Reference ExceptionFields ContextManager.
From SnakeEyes.Palladium Require Import Language SequentialWP ExpressionTransition
  HandlerAssets Phases PhaseWP PhaseRuns StageJob PrimitiveJob ManagerAssets StatementSlots
  WithTailRuns CaptureReport CaptureGraph CaptureStatement CatchHeap CatchHeapWP CatchProgram
  CatchReport ClearContext.

(* A report is returned unchanged to the caller. In particular
   clearing the context does not consume the getter's reference. *)
Section Clear.
  Context {S : Type}.
  Local Notation machine := (machine_state S nat).
  Variable read : sequential_job machine (reported_result nat).
  Variable clear : nat -> sequential_job machine unit.

  Definition clear_route (r : reported_result nat) :=
    match r.2.1 with Some e => inr (r,e) | None => inl r end.
  Definition clear_after := stage_job read
    (λ p, map_job (clear p.2) (λ _,p.1)) clear_route.

  Lemma clear_after_finishes σ r τ :
    job_finishes clear_after σ r τ <->
    ∃ mid, job_finishes read σ r mid ∧ match r.2.1 with
      | Some e => job_finishes (clear e) mid tt τ
      | None => τ = mid
      end.
  Proof.
    rewrite /clear_after stage_finishes. split.
    - intros (out & mid & H & Hnext). unfold clear_route in Hnext.
      destruct out as [a [[e|] x]].
      + apply map_finishes in Hnext as ([] & Hclear & ->). by exists mid.
      + destruct Hnext as [-> ->]. by exists mid.
    - intros (mid & Hread & Hclear). exists r,mid. split; first done.
      unfold clear_route. destruct r.2.1; last done. apply map_finishes. by exists tt.
  Qed.
End Clear.

Definition after_clear (w : link_world) (r : reported_result nat) :=
  match r.2.1 with Some e => clear_context w e | None => w end.

Section Binding.
  Context {S : Type} `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state S nat)}.
  Variable δ : gname.
  Variable project : S -> link_world.
  Variable allowed : S -> Prop.
  Variable clear : nat -> sequential_job (machine_state S nat) unit.
  Local Notation token := (ghost_var δ (1/2) (A:=machine_state S nat)).

  Definition clears_context := ∀ x s err Φ,
    allowed s -> instance_of (view clearing_fields) (project s) x = Some x ->
    token (s,err) -∗
    (∀ u, ⌜project u = clear_context (project s) x ∧ allowed u⌝ -∗
      token (u,err) -∗ Φ tt) -∗ job_wp δ (clear x) Φ.

  Variable γ : object_names.
  Variable frame : iProp Σ.
  Local Notation rt := (report_runtime γ δ project allowed catch_heap (λ w, (catch_extra γ w ∗ frame)%I)).
  Local Notation null := (λ v (_ : unit), ⌜v = @None nat⌝%I).
  Local Notation entry := (job_binding δ (λ p : nat * unit, clear p.1)).

  Theorem clear_field_wp :
    clears_context ->
    ⊢ set_link_spec clearing_fields rt (field_receiver γ) null ContextLink entry.
  Proof.
    intros Hclear. iIntros "!>" (p [] x e value w err) "%Hx [-> Hx] %Hv Hw".
    subst value. destruct (context_instance _ _ _ Hx) as [-> _].
    iDestruct "Hw" as (s [<- Hs]) "(Ht & Hg & Hextra & Hf)".
    iApply sequential_update.
    iMod (clear_graph γ _ _ err Hx with "Hg Hextra") as "[Hg Hextra]".
    iModIntro. iApply (Hclear _ _ _ _ Hs Hx with "Ht").
    iIntros (u Hu) "Ht". iSplitL "Hx"; first by iFrame.
    iExists (clear_context (project s) e).
    iSplit; first by iPureIntro; apply clear_field_exact.
    iExists u. by iFrame.
  Qed.
End Binding.

Definition logical_clear x := primitive_job
  (λ (σ : machine_state link_world nat) (_ : unit) τ, τ = (clear_context σ.1 x,σ.2)).

Lemma logical_clear_wp `{!invGS Σ, !ghost_varG Σ (machine_state link_world nat)} δ :
  clears_context δ id (λ _,True) logical_clear (Σ:=Σ).
Proof.
  intros x s err Φ _ _. iIntros "Ht Hk".
  iApply (wp_primitive _ _ (s,err) with "Ht").
  { by exists tt,(clear_context s x,err). }
  iIntros ([] τ ->) "Ht". iModIntro. by iApply ("Hk" $! (clear_context s x) with "[] Ht").
Qed.
