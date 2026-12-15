From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Finalizers.
From SnakeEyes.Iris Require Import Contract Ownership Reference Finalizers.

Section Calls.
  Context {E : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Variable ops : finalizer_ops Id E.
  Variable γ : object_names.
  Variable κ : gname.
  Variable exception_id : E -> Id.
  Variable slot : option E -> iProp Σ.
  Variable take : binding Σ unit (option E).
  Variable invoke : binding Σ Id (api_result unit E).
  Variable report : binding Σ Id unit.
  Variable restore : binding Σ (option E) unit.
  Local Notation state := (finalizer_store γ κ).
  Local Notation raised := (indicator_root γ exception_id).
  Implicit Types (x : Id) (w : finalizer_world Id) (old : option E).

  (* The surrounding driver saves the incoming indicator. Its root
     stays with the caller throughout the callback and error reporter. *)
  Definition take_spec : iProp Σ :=
    (□ ∀ old, slot old -∗ run take tt (λ saved, ⌜saved = old⌝ ∗ slot None))%I.

  Definition restore_spec : iProp Σ :=
    (□ ∀ old, slot None -∗ run restore old (λ _, slot old))%I.

  Definition invoke_spec : iProp Σ :=
    (□ ∀ x w, finalized κ x -∗ root γ x -∗ state w -∗ slot None -∗
      run invoke x (λ out, ∃ after, ⌜invoke_method ops x w out after⌝ ∗
        root γ x ∗ state after ∗ slot (pending_error out) ∗ raised (pending_error out)))%I.

  Definition report_spec : iProp Σ :=
    (□ ∀ x e w, finalized κ x -∗ root γ x -∗ state w -∗ slot (Some e) -∗ raised (Some e) -∗
      run report x (λ _, ∃ after, ⌜report_error ops x e w after⌝ ∗
        root γ x ∗ state after ∗ slot None))%I.

  Definition deliver : binding Σ Id unit.
  Proof.
    refine {| run := λ x Φ, run invoke x (λ out,
      match out with Returned tt => Φ tt | Raised _ => run report x Φ end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (out) "H". destruct out as [[]|e].
    - iApply ("Hk" with "H").
    - iApply (run_wand with "H Hk").
  Defined.

  Definition preserve : binding Σ Id unit.
  Proof.
    refine {| run := λ x Φ, run take tt (λ saved,
      run deliver x (λ _, run restore saved Φ)) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (saved) "H". iApply (run_wand deliver with "H").
    iIntros (?) "H". iApply (run_wand with "H Hk").
  Defined.

  Lemma report_and_resume x w :
    invoke_spec -∗ report_spec -∗ finalized κ x -∗ root γ x -∗ state w -∗ slot None -∗
    run deliver x (λ _, ∃ after, ⌜callback ops x w after⌝ ∗
      root γ x ∗ state after ∗ slot None)%I.
  Proof.
    iIntros "#Hinvoke #Hreport #Hmark Hx Hs Hslot".
    iApply (run_wand invoke with "(Hinvoke Hmark Hx Hs Hslot)").
    iIntros (out) "H". iDestruct "H" as (mid Hcall) "(Hx & Hs & Hslot & Herr)".
    destruct out as [[]|e].
    - iExists mid. iFrame. iPureIntro. by exists (Returned tt), mid.
    - iPoseProof ("Hreport" $! x e mid with "Hmark Hx Hs Hslot Herr") as "H".
      iApply (run_wand with "H"). iIntros (?) "H".
      iDestruct "H" as (after Herror) "H". iExists after. iFrame.
      iPureIntro. by exists (Raised e), mid.
  Qed.

  (* Beginning and ending the callback are logical updates around the
     supplied bindings. A history snapshot proves monotonicity even
     when callbacks recursively process other finalizers. *)
  Theorem run_finalizer x w old :
    armed w x -> take_spec -∗ invoke_spec -∗ report_spec -∗ restore_spec -∗
    state w -∗ slot old -∗ raised old ==∗
    run preserve x (λ _, |==> ∃ after, ⌜finalize_one ops x w after⌝ ∗
      state after ∗ finalized κ x ∗ slot old ∗ raised old)%I.
  Proof.
    iIntros (Harmed) "#Htake #Hinvoke #Hreport #Hrestore Hs Hslot Hold".
    iMod (begin_callback _ _ _ _ Harmed with "Hs") as "(Hs & #Hmark & Hx)".
    iDestruct (snapshot with "Hs") as "#Hhistory".
    iModIntro. iApply (run_wand take with "(Htake Hslot)").
    iIntros (saved) "[%Heq Hslot]". subst saved.
    iPoseProof (report_and_resume x (start w x) with "Hinvoke Hreport Hmark Hx Hs Hslot") as "H".
    iApply (run_wand deliver with "H"). iIntros (?) "H".
    iDestruct "H" as (returned Hcall) "(Hx & Hs & Hslot)".
    iApply (run_wand restore with "(Hrestore Hslot)"). iIntros (?) "Hslot".
    iDestruct (callback_protected with "Hs Hmark Hx") as %Hprotected.
    iDestruct (history_preserved _ _ (start w x) _ with "Hhistory Hs") as %Hremember.
    iMod (end_callback with "Hs Hx") as "Hs". iModIntro.
    iExists (finish returned x). iFrame "Hmark". iFrame. iPureIntro.
    split; first done. by exists returned.
  Qed.
End Calls.
