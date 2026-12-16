From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects GraphEdit
  RetryOnce ComplexMethods ComplexGraph ComplexCases ComplexRetry.
From SnakeEyes.Iris Require Import Contract Ownership GraphEdit GraphExecution
  Publication Indicator EditIndicator ScalarRetry Realization ComplexGraph ComplexCases.

Lemma release_edit next e w : live (heap w) e ->
  graph_edit (heap w) (heap (retire_indicator next e w)).
Proof. intros _. apply emitted_edit. Qed.

(* All example exceptions have class 1. The identifier observed here
   is the borrowed class, never a root to the error instance. *)
Definition borrowed k :=
  match k with GetterError => @Some nat 1 | _ => None end.
Lemma borrowed_indicator k :
  observed (exception_type heap) (@eq (option nat)) (retry_scene k)
    (pending (retry_reply true k)) (borrowed k).
Proof. rewrite visible_error. by destruct k; vm_compute. Qed.

Section Retry.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation handles := (logical_handle hold).
  Local Notation reset := (clear γ heap η retire_indicator).
  Local Notation query := (probe γ heap η).
  Local Notation action := (access profile true).

  Definition client := retry_probe (entry γ η true) reset query EditIndicator.test.

  Lemma client_real : realizable client.
  Proof.
    apply realize_retry_probe; [apply public_real|apply realize_clear|apply realize_probe].
  Qed.

  Theorem run_client q x w :
    handles q x -∗ current w None -∗
    run client q (post current handles (exception_type heap) (@eq (option nat))
      action dismiss q x w).
  Proof.
    iIntros "Hx Hw".
    iApply (run_retry_probe (entry γ η true) reset query EditIndicator.test current
      handles (exception_type heap) (@eq (option nat)) action dismiss q x w
      with "[] [] [] [] Hx Hw").
    - iApply public_spec.
    - iApply test_ok.
    - iApply probe_ok.
    - iApply (clear_ok γ heap η retire_indicator release_edit).
  Qed.

  Theorem run_exact k :
    hold receiver -∗ current (start k) None -∗ run client receiver
      (λ v, ⌜v = borrowed k⌝ ∗ hold receiver ∗
        current (retry_scene k) (pending (retry_reply true k)))%I.
  Proof.
    iIntros "Hx Hw".
    iPoseProof (run_client receiver receiver (start k) with "[Hx] Hw") as "H"; first by iFrame.
    iApply (run_wand with "H").
    iIntros (v) "[[_ Hx] H]". iDestruct "H" as (out after Hstep Hv) "Hw".
    apply (retry_at true k) in Hstep as [-> ->]. iFrame.
    iPureIntro. exact (eq_trans Hv (eq_sym (borrowed_indicator k))).
  Qed.

  (* A take/restore pair keeps ownership throughout. It therefore
     avoids the edit performed by the clearing path. *)
  Lemma save_first_error :
    hold receiver -∗ current (start BodyError) None -∗
    run (entry γ η true) receiver (λ out,
      run (take γ heap η) tt (λ old,
      run (put γ heap η retire_indicator) old (λ _,
      run query tt (λ v, ⌜out = Raised body_error ∧ v = Some 1%nat⌝ ∗ hold receiver ∗
        current (final BodyError) (Some body_error)))))%I.
  Proof.
    iIntros "Hx Hw". iPoseProof (public_spec γ η true) as "#Hfirst".
    iApply (run_wand with "(Hfirst [Hx] Hw)"); first by iFrame.
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[[_ Hx] Hw]".
    apply (component_call BodyError true) in Hstep as [-> ->].
    iPoseProof (run_restore_probe current (exception_type heap) (@eq (option nat))
      (reference γ) (release retire_indicator) (take γ heap η)
      (put γ heap η retire_indicator) query (final BodyError) (Some body_error)
      with "[] [] [] Hw") as "H".
    { iApply take_ok. }
    { iApply (put_ok γ heap η retire_indicator release_edit). }
    { iApply probe_ok. }
    iApply (run_wand with "H"). iIntros (old) "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    iApply (run_wand with "H"). iIntros (v) "[%Hv $]". iFrame "Hx".
    iPureIntro. split; first done. exact Hv.
  Qed.
End Retry.

Theorem all_retries `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)} k :
  ⊢ |==> ∃ γ η, root γ receiver ∗
    edit_state γ heap η (retry_scene k) (pending (retry_reply true k)).
Proof.
  iMod (bootstrap (start k)) as (γ η) "[Hx Hw]".
  iPoseProof (run_exact γ η k with "Hx Hw") as "H".
  iMod (client_real γ η receiver _ with "H") as (v) "(_ & Hx & Hw)".
  iExists γ,η. by iFrame.
Qed.
