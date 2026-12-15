From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Guarded Recursion Text.
From SnakeEyes.Iris Require Import Contract Effects Argument.
Require SnakeEyes.Iris.Recursion.

Section Guarded.
  Context {Σ : gFunctors} {W D E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable depth : W -> D.
  Variable permit : D -> iProp Σ.
  Variable enter : effect W unit E.
  Variable leave : option E -> W -> W -> Prop.
  Variable guard : binding Σ unit (api_result unit E).
  Variable resume : binding Σ unit unit.

  Definition acquire_spec : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run_effect runtime guard tt enter w
      (λ out mid, match out with Returned _ => permit (depth mid) | Raised _ => emp end))%I.

  Definition resume_spec : iProp Σ :=
    (□ ∀ w err, permit (depth w) -∗ runtime w err -∗ run resume tt
      (λ _, ∃ after, ⌜leave err w after⌝ ∗ runtime after err))%I.

  Context {A R : Type}.
  Variable body : binding Σ A (api_result R E).

  Definition guarded_binding : binding Σ A (api_result R E) :=
    dependent_binding (λ a, reindex_binding
      (chain_binding guard (cleanup_binding (reindex_binding body (λ _ : unit, a)) resume))
      (λ _, tt)).

  (* Failed entry skips both the body and the leave operation. On
     either body exit the original permit closes the guard. *)
  Lemma run_guarded arg (action : effect W R E)
      (P : iProp Σ) (Q : api_result R E -> iProp Σ) w :
    balanced_by depth action ->
    acquire_spec -∗ resume_spec -∗ P -∗ runtime w None -∗
    (∀ e, P -∗ Q (Raised e)) -∗
    (∀ mid, ⌜enter w (Returned tt) mid⌝ -∗ P -∗ runtime mid None -∗
       run_effect runtime body arg action mid (λ out _, Q out)) -∗
    run_effect runtime guarded_binding arg (with_guard enter leave action) w (λ out _, Q out).
  Proof.
    iIntros (Hbalanced) "#Hguard #Hresume HP Hw Herror Hbody".
    iPoseProof (run_effect_frame _ _ _ _ _ _ P with "HP (Hguard Hw)") as "H".
    iApply (run_chain runtime guard
      (cleanup_binding (reindex_binding body (λ _ : unit, arg)) resume) tt enter
      (λ _, cleanup (λ _ : unit, leave) tt action) w _ (λ out _, Q out)
      with "H [Herror] [Hbody]").
    - iIntros (e after _) "[HP _]". by iApply "Herror".
    - iIntros ([] mid Henter) "[HP Hpermit] Hw".
      iApply (run_cleanup runtime (reindex_binding body (λ _ : unit, arg)) resume
        tt action (λ _ : unit, leave) mid (λ out _, Q out) (λ out _, Q out)
        with "(Hbody [//] HP Hw) [Hpermit]").
      iIntros (out last Hcall) "Hrefs Hw".
      iEval (rewrite (Hbalanced mid out last Hcall)) in "Hpermit".
      iApply (run_wand with "(Hresume Hpermit Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hleave) "Hw". iExists after. by iFrame.
  Qed.
End Guarded.

Lemma unit_guarded_equiv {Σ R E} (guard : binding Σ unit (api_result unit E))
    (resume : binding Σ unit unit) (call : binding Σ unit (api_result R E)) Φ :
  run (guarded_binding guard resume call) tt Φ ⊣⊢
  run (chain_binding guard (cleanup_binding call resume)) tt Φ.
Proof.
  iSplit; iIntros "H"; iApply (run_wand guard tt with "H"); iIntros ([[]|e]) "H"; done.
Qed.

Section Recursion.
  Context {Σ : gFunctors} {W E Place : Type}.
  Variable runtime : call_state W -> option E -> iProp Σ.
  Variable overflow : text -> W -> E -> W -> Prop.
  Variable location : Place -> text -> iProp Σ.
  Variable permit : Z -> iProp Σ.

  Lemma acquire_recursion entry p bytes :
    location_string bytes ->
    □ location p bytes -∗ Iris.Recursion.enter_spec runtime overflow location permit entry -∗
    acquire_spec runtime c_left permit (enter_call overflow bytes)
      (reindex_binding entry (λ _ : unit, p)).
  Proof.
    intros Hloc. iIntros "#Hwhere #Henter !>" (s) "Hs".
    iApply (run_wand entry p with "(Henter [//] Hwhere Hs)").
    iIntros (out) "[_ H]". iDestruct "H" as (mid Hstep) "[Hguard Hw]".
    iExists mid. destruct out; by iFrame.
  Qed.

  Lemma resume_recursion entry :
    Iris.Recursion.leave_spec runtime permit entry ⊣⊢
    resume_spec runtime c_left permit resume_call entry.
  Proof.
    iSplit; iIntros "#H !>" (s err) "Hpermit Hw";
      iApply (run_wand with "(H Hpermit Hw)").
    - iIntros (_) "Hw". iExists (leave_call s). by iFrame.
    - iIntros (_) "Hr". by iDestruct "Hr" as (after ->) "Hw".
  Qed.

  Lemma run_balanced_call {A R} enter leave p bytes
      (body : binding Σ A (api_result R E)) arg (action : effect (call_state W) R E)
      (P : iProp Σ) (Q : api_result R E -> iProp Σ) s :
    location_string bytes -> balanced_by c_left action ->
    □ location p bytes -∗ Iris.Recursion.enter_spec runtime overflow location permit enter -∗
    Iris.Recursion.leave_spec runtime permit leave -∗ P -∗ runtime s None -∗
    (∀ e, P -∗ Q (Raised e)) -∗
    (∀ mid, ⌜enter_call overflow bytes s (Returned tt) mid⌝ -∗ P -∗ runtime mid None -∗
       run_effect runtime body arg action mid (λ out _, Q out)) -∗
    run_effect runtime (guarded_binding (reindex_binding enter (λ _ : unit, p)) leave body)
      arg (guarded_call overflow bytes action) s (λ out _, Q out).
  Proof.
    intros Hloc Hbalanced. rewrite resume_recursion.
    iIntros "Hwhere Henter Hleave HP Hs Herror Hbody".
    iPoseProof (acquire_recursion enter p bytes Hloc with "Hwhere Henter") as "Henter".
    by iApply (run_guarded runtime c_left permit (enter_call overflow bytes) resume_call
      (reindex_binding enter (λ _ : unit, p)) leave body arg action P Q s Hbalanced
      with "Henter Hleave HP Hs Herror Hbody").
  Qed.
End Recursion.
