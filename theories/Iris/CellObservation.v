From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Integral
  IntegerWidths MethodIndex IndexedInteger OverflowCell LongObservation CellObservation.
From SnakeEyes.Iris Require Import Contract Effects Ownership Tracing GraphTransition
  Realization StorageRead Methods Publication LengthConversion MethodIndex LongOrder RealizeMethodIndex
  OutputCell OverflowCell CellCallback LongObservation.
Require SnakeEyes.Iris.HashInteger.

Section Values.
  Context `{!ghost_varG Σ Z}.

  Definition writable slot : iProp Σ := (∃ old : Z, ghost_var slot 1 old)%I.
  Definition stored slot (n : Z) : iProp Σ := ghost_var slot 1 n.

  Lemma assign_contract : ⊢ write_spec writable stored assign.
  Proof.
    iIntros "!>" (slot [old|] n _) "Hs".
    - iExists old. iFrame. iIntros "$".
    - iDestruct "Hs" as (old) "Hs". iExists old. iFrame. iIntros "$".
  Qed.
End Values.

Definition invocation_events (out : api_result nat nat) :=
  match out with Returned _ => [IndexCall] | Raised _ => [] end.

Section Execution.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat), !ghost_varG Σ Z}.
  Variable γ : object_names.
  Variable η : gname.
  Variable n : Z.
  Variable promote : bool.
  Variable first last : Z -> Z.
  Local Notation hold := (root γ).
  Local Notation current := (state (W:=history) γ pool η).
  Local Notation proto := (protocol n promote).
  Local Notation m := (profile n promote).
  Local Notation step := (advance first last).

  (* The edits execute inside the two callbacks. In particular, the
     same drop binding runs inside validation if the warning raises. *)
  Definition call := callback (invoke γ η) (λ out,
    ghost_edit (λ old, fold_left step (invocation_events out) old)).
  Definition release := callback (drop γ η) (λ _, ghost_edit last).
  Definition inspect_index slot :=
    acquire_binding (inspect γ η n) (retain γ η) (call slot)
      (validate_binding (inspect γ η n) (fail γ η) (warn γ η promote) (release slot)).
  Definition execute := convert_binding assign (HashInteger.payload_binding (inspect γ η n))
    (with_cell inspect_index) (with_cell release).

  Section Tracking.
    Variable slot : gname.
    Variable start : history.
    Local Notation track := (tracking (ghost_var slot 1) step 0%Z start).

    Definition watching w err := (current w err ∗ track w)%I.

    Lemma read_watching :
      ⊢ integer_view_spec watching hold proto (inspect γ η n).
    Proof.
      iIntros "!>" (x w) "Hx [Hw Htrack]".
      iPoseProof (inspect_spec γ η n promote) as "#Hread".
      iApply (run_wand with "(Hread Hx Hw)"). iIntros (view) "(%Hview & Hx & Hw)".
      by iFrame.
    Qed.

    Lemma retain_watching :
      ⊢ index_retain_spec proto watching hold (retain γ η).
    Proof.
      iIntros "!>" (x w v Hv) "Hx [Hw Htrack]".
      iPoseProof (retain_spec γ η n promote) as "#Hretain".
      iApply (run_wand with "(Hretain [//] Hx Hw)").
      iIntros (_) "(Hx & Hy & Hw)". by iFrame.
    Qed.

    Lemma fail_watching :
      ⊢ invalid_index_spec watching hold proto (fail γ η).
    Proof.
      iIntros "!>" (x w Hv) "Hx [Hw Htrack]".
      iPoseProof (fail_spec γ η n promote) as "#Hfail".
      iApply (run_wand with "(Hfail [//] Hx Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hx Hw]".
      have Ha : after = w by destruct Hstep as (e & _ & _ & ->). subst after.
      iExists w. by iFrame.
    Qed.

    Lemma warn_watching :
      ⊢ index_warning_spec watching hold proto (warn γ η promote).
    Proof.
      iIntros "!>" (x w v Hv) "Hx [Hw Htrack]".
      iPoseProof (warn_spec γ η n promote) as "#Hwarn".
      iApply (run_wand with "(Hwarn [//] Hx Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hx Hw]".
      have Ha : after = w ++ [Warn] by exact (proj2 Hstep). subst after.
      iDestruct (extend_tracking _ _ _ _ _ [Warn] with "Htrack") as (old) "[Hs Hclose]".
      iExists (w ++ [Warn]). iSplit; first done. iFrame "Hx Hw". by iApply "Hclose".
    Qed.

    Lemma drop_watching :
      ⊢ drop_value_spec watching hold (release_index proto) (release slot).
    Proof.
      iIntros "!>" (x err w) "Hx [Hw Htrack]".
      iPoseProof (LongObservation.drop_spec γ η n promote) as "#Hdrop".
      iApply (run_wand (drop γ η) with "(Hdrop Hx Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hstep) "Hw".
      change (after = w ++ [Drop x err]) in Hstep. subst after.
      iApply (run_tracked_edit step slot 0%Z start w [Drop x err] with "Htrack").
      iIntros "Htrack". iExists (w ++ [Drop x err]). by iFrame.
    Qed.

    Lemma call_watching : ⊢ index_method_spec methods proto watching hold (call slot).
    Proof.
      iIntros "!>" (x w Hx) "Hx [Hw Htrack]".
      iPoseProof (invoke_spec γ η n promote) as "#Hcall".
      iApply (run_wand (invoke γ η) with "(Hcall [//] Hx Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[Hresult Hw]".
      have Hevents : after = w ++ invocation_events out.
      { apply (method_answer n promote x w) in Hstep as [-> ->].
        unfold answer. destruct (lookup w x); first done. by rewrite /= app_nil_r. }
      subst after. iApply (run_tracked_edit step slot 0%Z start w (invocation_events out)
        with "Htrack"). iIntros "Htrack".
      iExists (w ++ invocation_events out). by iFrame.
    Qed.

    Theorem index_watching :
      ⊢ acquire_index_spec watching hold (method_index methods proto) (inspect_index slot).
    Proof.
      iApply implement_method_index.
      - iApply read_watching.
      - iApply retain_watching.
      - iApply call_watching.
      - iApply implement_validation.
        + iApply read_watching.
        + iApply fail_watching.
        + iApply warn_watching.
        + iApply drop_watching.
    Qed.
  End Tracking.

  Lemma acquire_contract :
    ⊢ acquire_spec m (callbacks first last) current hold stored (with_cell inspect_index).
  Proof.
    iIntros "!>" (x slot w) "Hx Hs Hw".
    iPoseProof (index_watching slot w) as "#Hindex".
    iPoseProof (start_tracking (ghost_var slot 1) step 0%Z w with "Hs") as "Htrack".
    iApply (run_wand (inspect_index slot) with "(Hindex Hx [Hw Htrack])"); first by iFrame.
    iIntros (out) "H". iDestruct "H" as (after Hstep) "([Hx Htmp] & Hw & Htrack)".
    iDestruct "Htrack" as (events Hevents) "Hs".
    iExists after, (fold_left step events 0%Z). iFrame.
    iPureIntro. split; first done. by exists events.
  Qed.

  Lemma release_contract :
    ⊢ OverflowCell.drop_spec m (callbacks first last) current hold stored (with_cell release).
  Proof.
    iIntros "!>" (x slot w seen) "Hx Hs Hw".
    iPoseProof (LongObservation.drop_spec γ η n promote) as "#Hdrop".
    iApply (run_wand (drop γ η) with "(Hdrop Hx Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hstep) "Hw".
    iApply (run_edit last with "Hs"). iIntros "Hs". iExists after, (last seen). by iFrame.
  Qed.

  Theorem contract :
    ⊢ cell_spec current (logical_handle hold) writable stored
        (convert m (callbacks first last)) execute.
  Proof.
    iApply implement_convert.
    - iApply assign_contract.
    - iApply read_method_integer. iApply inspect_spec.
    - iApply acquire_contract.
    - iApply release_contract.
  Qed.

  Lemma realize_release slot : realizable (release slot).
  Proof. apply realize_callback; first apply realize_transition. intros. apply realize_edit. Qed.

  Lemma realize : realizable execute.
  Proof.
    apply realize_convert.
    - apply realize_assign.
    - apply realize_payload, realize_storage_read.
    - apply realize_with_cell. intros slot. apply realize_acquire_index.
      + apply realize_storage_read.
      + apply realize_transition.
      + apply realize_callback; first apply realize_transition. intros. apply realize_edit.
      + apply realize_validate_index.
        * apply realize_storage_read.
        * apply realize_transition.
        * apply realize_transition.
        * apply realize_release.
    - apply realize_with_cell, realize_release.
  Qed.

  Lemma run_exact slot :
    hold source -∗ writable slot -∗ current [] None -∗
    run execute (source,slot) (λ out,
      ⌜out = result n promote⌝ ∗ hold source ∗ stored slot (final_value first last n promote) ∗
      current (final_history promote) (pending (result n promote)))%I.
  Proof.
    iIntros "Hx Hs Hw".
    iApply (run_cell current (logical_handle hold) writable stored
      (convert m (callbacks first last)) execute source slot source [] with "[] [Hx] Hs Hw").
    - iApply contract.
    - by iFrame.
    - iIntros (out flag after Hstep) "[_ Hx] Hs Hw".
      apply (output_exact first last n promote) in Hstep as (-> & -> & ->). by iFrame.
  Qed.

  Theorem execute_exact slot :
    hold source -∗ writable slot -∗ current [] None ==∗
    hold source ∗ stored slot (final_value first last n promote) ∗
      current (final_history promote) (pending (result n promote)).
  Proof.
    iIntros "Hx Hs Hw". iPoseProof (run_exact slot with "Hx Hs Hw") as "H".
    iMod (realize (source,slot) _ with "H") as (out _) "H". done.
  Qed.
End Execution.

Section Probe.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat), !ghost_varG Σ Z}.
  Local Notation current γ η := (state (W:=history) γ pool η).
  Local Notation test γ η n promote := (execute γ η n promote index_write release_write).

  (* The precondition, including an arbitrary old cell value, is
     constructible without any prior object or exception resource. *)
  Theorem run_probe n promote :
    ⊢ |==> ∃ γ η slot, run (test γ η n promote) (source,slot) (λ out,
      ⌜out = result n promote⌝ ∗ root γ source ∗ stored slot (probe n promote) ∗
      current γ η (final_history promote) (pending (result n promote)))%I.
  Proof.
    iMod LongObservation.bootstrap as (γ η) "[Hx Hw]".
    iMod (ghost_var_alloc 42%Z) as (slot) "Hs". iModIntro.
    iExists γ,η,slot. rewrite -probe_exact.
    iApply (run_exact with "Hx [Hs] Hw"). iExists 42%Z. done.
  Qed.

  Theorem probe_finished n promote :
    ⊢ |==> ∃ γ η slot, root γ source ∗ stored slot (probe n promote) ∗
      current γ η (final_history promote) (pending (result n promote)).
  Proof.
    iMod (run_probe n promote) as (γ η slot) "H".
    iMod (realize γ η n promote index_write release_write (source,slot) _ with "H")
      as (out _) "H". iExists γ,η,slot. done.
  Qed.
End Probe.
