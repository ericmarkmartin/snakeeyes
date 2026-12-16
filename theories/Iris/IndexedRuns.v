From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph Result Effects EffectTrace
  Integral MethodIndex Conversion IndexedInteger IndexedResult IndexedPool IndexedObservation.
From SnakeEyes.Iris Require Import Contract Effects Ownership Tracing GraphBootstrap GraphTransition
  Realization StorageRead Methods Publication LengthConversion MethodIndex RealizeMethodIndex
  IndexedResult IndexedAcquisition ObjectCall RootedOperation Loan RealizeEffects PublishedExecution IndexedObservation.

Local Open Scope Z_scope.

Section Execution.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (state (W:=history) γ pool η).
  Local Notation loan := (logical_handle hold).
  Local Notation owned := (owned_binding (E:=nat) (@eq (option nat)) loan).

  (* The caller gets back its original root on every path. The
     independent new root or indicator follows from executing the
     published binding, including when a result aliases the caller. *)
  Lemma execute {A : Type} (entry : binding Σ A (option nat)) a action x w out after :
    realizable entry -> effect_at action w out after ->
    run_effect current (owned entry) a action w (λ _ _, loan x x) ==∗
    hold x ∗ success_refs hold out ∗ current after (pending out).
  Proof.
    exact (execute_returning current hold entry a action x w out after).
  Qed.

  Lemma execute_index cfg x w out after :
    effect_at (public_index (profile cfg) x) w out after ->
    hold x -∗ current w None ==∗ hold x ∗ success_refs hold out ∗ current after (pending out).
  Proof.
    iIntros (Hknown) "Hx Hw".
    iApply (execute (index_call γ η cfg) x _ x _ out after (realize_index_call γ η cfg) Hknown).
    iPoseProof (published_index γ η cfg) as "#Hapi".
    by iApply ("Hapi" with "[Hx] Hw"); iFrame.
  Qed.

  Lemma execute_base cfg x b w out after :
    effect_at (to_base (profile cfg) (service cfg) x b) w out after ->
    hold x -∗ current w None ==∗ hold x ∗ success_refs hold out ∗ current after (pending out).
  Proof.
    iIntros (Hknown) "Hx Hw".
    iApply (execute (base_call γ η cfg) (x,b) _ x _ out after (realize_base_call γ η cfg) Hknown).
    iPoseProof (published_base γ η cfg) as "#Hapi".
    by iApply ("Hapi" $! x b b x w with "[//] [Hx] Hw"); iFrame.
  Qed.

  Theorem index_run cfg :
    hold source -∗ current [] None ==∗
    hold source ∗ success_refs hold (index_output cfg) ∗
    current (index_trace cfg) (pending (index_output cfg)).
  Proof. iApply (execute_index cfg source [] _ _ (index_exact cfg)). Qed.

  Theorem base_run cfg b :
    hold source -∗ current [] None ==∗
    hold source ∗ success_refs hold (base_output cfg b) ∗
    current (base_trace cfg b) (pending (base_output cfg b)).
  Proof. iApply (execute_base cfg source b [] _ _ (base_exact cfg b)). Qed.

  Lemma alias_run n :
    cutoff <= Z.abs n ->
    hold source -∗ current [] None ==∗ hold source ∗ hold source ∗
      current [Invoke; Warn; Render temporary 10; Drop temporary None] None.
  Proof.
    intros Hn. destruct (alias_trace n Hn) as (_ & _ & Hrun & _).
    iApply (execute_base (alias_plan n) source 10 [] _ _ Hrun).
  Qed.

  Lemma exact_twice (cfg : plan) w :
    hold integer -∗ current w None ==∗
    hold integer ∗ hold integer ∗ hold integer ∗ current w None.
  Proof.
    iIntros "Hx Hw".
    iMod (execute_index cfg integer w _ _ (direct_exact cfg w) with "Hx Hw") as "(Hx & H1 & Hw)".
    iMod (execute_index cfg integer w _ _ (direct_exact cfg w) with "Hx Hw") as "(Hx & H2 & Hw)".
    by iFrame.
  Qed.

  Lemma release_one (cfg : plan) x w :
    hold x -∗ current w None ==∗ current (w ++ [Drop x None]) None.
  Proof.
    iIntros "Hx Hw". iPoseProof (drop_spec γ η cfg) as "#Hdrop".
    iPoseProof ("Hdrop" $! x None w with "Hx Hw") as "H".
    iMod (realize_transition (W:=history) (Σ:=Σ) γ pool η
      (λ x w err, (tt,w ++ [Drop x err],err)) (@Some nat) (λ _, @None nat)
      x _ with "H") as (_) "H".
    iDestruct "H" as (after ->) "$". done.
  Qed.
End Execution.

Section Closed.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat)}.
  Local Notation current γ η := (state (W:=history) γ pool η).

  Lemma bootstrap x :
    live pool x -> ⊢ |==> ∃ γ η, root γ x ∗ current γ η [] None.
  Proof.
    iIntros (Hx). iMod (bootstrap_graph pool ∅ closed) as (γ) "([Hs _] & _ & _)".
    { intros obj. by rewrite gmultiset_elem_of_empty. }
    iMod (root_acquire γ _ _ x Hx with "Hs") as "[Hs Hx]".
    iMod (ghost_var_alloc (([] : history),(None : option nat))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hx". iExists _. by iFrame.
  Qed.

  Theorem release_alias n :
    cutoff <= Z.abs n ->
    ⊢ |==> ∃ γ η, root γ source ∗ current γ η
      [Invoke; Warn; Render temporary 10; Drop temporary None; Drop source None] None.
  Proof.
    iIntros (Hn). iMod (bootstrap source) as (γ η) "[Hx Hw]".
    { apply check_live_exact. vm_compute. done. }
    iMod (alias_run γ η n Hn with "Hx Hw") as "(Hx & Hout & Hw)".
    iMod (release_one γ η (alias_plan n) source _ with "Hout Hw") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem copy_then_reuse_twice n :
    let nums := numbers_for (Plan n false false Standard) in
    let final := [Invoke; Warn; Copy; Drop temporary None] in
    ⊢ |==> ∃ γ η y, root γ source ∗ root γ y ∗ root γ y ∗ root γ y ∗
      ⌜exact_integer nums final y ∧ integer_payload nums final y = Some n⌝ ∗
      current γ η final None.
  Proof.
    intros nums final. set (cfg := Plan n false false Standard).
    iMod (bootstrap source) as (γ η) "[Hx Hw]".
    { apply check_live_exact. vm_compute. done. }
    iMod (index_run γ η cfg with "Hx Hw") as "(Hx & Hcopy & Hw)".
    iMod (exact_twice γ η cfg _ with "Hcopy Hw") as "(H1 & H2 & H3 & Hw)".
    iModIntro. iExists γ,η,integer. by iFrame.
  Qed.
End Closed.
