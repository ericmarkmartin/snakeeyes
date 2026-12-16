From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace
  IntegerWidths MethodIndex IndexedInteger LongObservation NumberSize NumberObservation.
From SnakeEyes.Iris Require Import Contract Effects Keyed Ownership GraphTransition
  Realization StorageRead OperatorPhase Publication LengthConversion MethodIndex
  RealizeMethodIndex LongObservation ExceptionFilter NumberSize.

Section Computation.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable n : Z.
  Variable promote : bool.
  Variable choice : request.
  Local Notation current := (state (W:=history) γ pool η).
  Local Notation hold := (root γ).
  Local Notation optional := (accepted_ref hold).
  Local Notation m := (profile n promote).
  Local Notation handler := (policy choice).
  Local Notation step := (transition (W:=history) γ pool η).
  Local Notation no_ref := (λ _, @None nat).
  Local Notation err := (argument choice).
  Local Notation output := (result n promote choice).
  Local Notation final := (final_history n promote choice).

  Definition classify := storage_read current (λ _ e, Some (Nat.eqb e overflow_id)).

  (* Removing the old indicator consumes its root. Replacement, if
     requested, then issues a new one independently of the class loan. *)
  Definition dismiss : binding Σ nat unit :=
    step (λ e w _, (tt,w ++ [Drop e None],None)) no_ref no_ref.
  Definition replace : binding Σ (nat * nat) (api_result Z nat) :=
    step (λ _ w _, (Raised (replacement choice),w,Some (replacement choice))) no_ref no_ref.

  Definition acquire := acquire_binding (inspect γ η n) (retain γ η) (invoke γ η)
    (validate_binding (inspect γ η n) (fail γ η) (warn γ η promote) (drop γ η)).
  Definition execute := number_binding (report γ η) classify dismiss replace (drop γ η) acquire.

  Lemma classify_spec : ⊢ exception_test_spec current (is_overflow handler) classify.
  Proof.
    iIntros "!>" (e w) "Hw". iApply (run_storage_read with "Hw"); first done.
    iIntros "Hw". by iFrame.
  Qed.

  Lemma dismiss_spec :
    ⊢ exception_clear_spec current (is_overflow handler) (clear_overflow handler) dismiss.
  Proof.
    iIntros "!>" (e w _) "Hw".
    iApply (run_transition with "Hw []"); [done|done|done|].
    iIntros "Hw _". iExists (w ++ [Drop e None]). by iFrame.
  Qed.

  Lemma replacement_spec : ⊢ replace_spec handler current hold replace.
  Proof.
    iIntros "!>" (cls item w) "Hcls Hx Hw".
    iApply (run_transition with "Hw []"); [|done|done|].
    - destruct choice; apply check_live_exact; vm_compute; done.
    - iIntros "Hw _". iExists w. iFrame. iPureIntro. by exists (replacement choice).
  Qed.

  Lemma acquire_contract : ⊢ acquire_index_spec current hold (index m) acquire.
  Proof.
    iApply implement_method_index.
    - iApply inspect_spec.
    - iApply retain_spec.
    - iApply invoke_spec.
    - iApply implement_validation.
      + iApply inspect_spec.
      + iApply fail_spec.
      + iApply warn_spec.
      + iApply drop_spec.
  Qed.

  Theorem contract :
    ⊢ size_spec m handler current (logical_handle hold) (logical_handle optional) allowed execute.
  Proof.
    iApply implement_number.
    - iApply report_contract.
    - iApply classify_spec.
    - iApply dismiss_spec.
    - iApply replacement_spec.
    - iApply drop_spec.
    - iApply acquire_contract.
  Qed.

  Lemma realize : realizable execute.
  Proof.
    apply realize_number.
    - apply realize_transition.
    - apply realize_storage_read.
    - apply realize_transition.
    - apply realize_transition.
    - apply realize_transition.
    - apply realize_acquire_index.
      + apply realize_storage_read.
      + apply realize_transition.
      + apply realize_transition.
      + apply realize_validate_index; first apply realize_storage_read; apply realize_transition.
  Qed.

  Theorem run_exact :
    hold source -∗ optional err -∗ current [] None -∗
    run execute (source,err) (λ out,
      ⌜out = output⌝ ∗ hold source ∗ optional err ∗ current final (pending output))%I.
  Proof.
    iIntros "Hx Herr Hw".
    have Hallowed : valid allowed [] source err by destruct choice.
    iPoseProof (run_number_known m handler current (logical_handle hold)
      (logical_handle optional) allowed execute source err source err [] output final
      Hallowed (size_exact n promote choice) with "[] [Hx] [Herr] Hw") as "H".
    - iApply contract.
    - by iFrame.
    - by iFrame.
    - iApply (run_wand with "H"). iIntros (out) "($ & [_ $] & [_ $] & $)".
  Qed.

  Theorem execute_exact :
    hold source -∗ optional err -∗ current [] None ==∗
    hold source ∗ optional err ∗ current final (pending output).
  Proof.
    iIntros "Hx Herr Hw". iPoseProof (run_exact with "Hx Herr Hw") as "H".
    iMod (realize (source,err) _ with "H") as (out _) "H". done.
  Qed.
End Computation.

Section Execution.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat)}.
  Variable n : Z.
  Variable promote : bool.
  Variable choice : request.
  Local Notation err := (argument choice).
  Local Notation current γ η := (state (W:=history) γ pool η).
  Local Notation output := (result n promote choice).
  Local Notation final := (final_history n promote choice).

  Lemma bootstrap :
    ⊢ |==> ∃ γ η, root γ source ∗ accepted_ref (root γ) err ∗ current γ η [] None.
  Proof.
    iMod LongObservation.bootstrap as (γ η) "[Hx Hw]".
    iDestruct "Hw" as (rs) "(Hs & Hv & He)".
    iMod (take_root γ pool rs err with "Hs") as (next) "[Hs Herr]".
    { destruct choice; first done. all: apply check_live_exact; vm_compute; done. }
    iExists γ,η. iFrame "Hx Herr". iExists next. by iFrame.
  Qed.

  Theorem finished :
    ⊢ |==> ∃ γ η, root γ source ∗ accepted_ref (root γ) err ∗
      current γ η final (pending output).
  Proof.
    iMod bootstrap as (γ η) "(Hx & Herr & Hw)".
    iMod (execute_exact γ η n promote choice with "Hx Herr Hw") as "H".
    iExists γ,η. done.
  Qed.
End Execution.
