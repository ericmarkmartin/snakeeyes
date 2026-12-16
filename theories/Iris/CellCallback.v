From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Realization.

(* A callback that can reach an output cell performs its edit before
   returning control, including on an exceptional result. *)
Section Callback.
  Context {Σ : gFunctors} {A B L : Type}.

  Definition with_cell (entry : L -> binding Σ A B) : binding Σ (A * L) B.
  Proof.
    refine {| run := λ args, run (entry args.2) args.1 |}.
    iIntros (args Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  Definition callback (entry : binding Σ A B) (edit : B -> binding Σ L unit) (slot : L) :
      binding Σ A B.
  Proof.
    refine {| run := λ a Φ, run entry a (λ b, run (edit b) slot (λ _, Φ b)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (b) "H".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_with_cell entry :
    (forall l, realizable (entry l)) -> realizable (@with_cell entry).
  Proof. intros Hentry [a l] Φ. apply (Hentry l a). Qed.

  Lemma realize_callback entry edit slot :
    realizable entry -> (forall b, realizable (edit b)) ->
    realizable (callback entry edit slot).
  Proof.
    iIntros (Hentry Hedit a Φ) "H". iMod (Hentry a _ with "H") as (b) "H".
    iMod (Hedit b slot _ with "H") as (_) "H". by iExists b.
  Qed.
End Callback.

Section History.
  Context {Σ : gFunctors} {Event V : Type}.
  Variable stored : V -> iProp Σ.
  Variable advance : V -> Event -> V.
  Variable initial : V.
  Variable start : list Event.

  (* Track just the suffix that this invocation appended. A nested
     call can return its observation at a later prefix. *)
  Definition tracking (current : list Event) : iProp Σ :=
    (∃ events, ⌜current = start ++ events⌝ ∗ stored (fold_left advance events initial))%I.

  Lemma start_tracking : stored initial -∗ tracking start.
  Proof. iIntros "Hs". iExists []. rewrite app_nil_r. by iFrame. Qed.

  Lemma extend_tracking current more :
    tracking current -∗
    (∃ old, stored old ∗
      (stored (fold_left advance more old) -∗ tracking (current ++ more))).
  Proof.
    iIntros "H". iDestruct "H" as (events ->) "Hs". iExists _. iFrame "Hs".
    iIntros "Hs". iExists (events ++ more). rewrite app_assoc fold_left_app. by iFrame.
  Qed.
End History.

Section Ghost.
  Context `{!ghost_varG Σ V}.

  Definition ghost_edit (f : V -> V) : binding Σ gname unit.
  Proof.
    refine {| run := λ slot Φ, (∃ old, ghost_var slot 1 old ∗
      (ghost_var slot 1 (f old) -∗ Φ tt))%I |}.
    iIntros (slot Φ Ψ) "H Hk". iDestruct "H" as (old) "[Hs H]". iExists old.
    iFrame "Hs". iIntros "Hs". by iApply "Hk"; iApply "H".
  Defined.

  Lemma run_edit f slot old Φ :
    ghost_var slot 1 old -∗ (ghost_var slot 1 (f old) -∗ Φ tt) -∗
    run (ghost_edit f) slot Φ.
  Proof. iIntros "Hs Hk". iExists old. by iFrame. Qed.

  Lemma run_tracked_edit {Event} (advance : V -> Event -> V) slot initial start current more Φ :
    tracking (ghost_var slot 1) advance initial start current -∗
    (tracking (ghost_var slot 1) advance initial start (current ++ more) -∗ Φ tt) -∗
    run (ghost_edit (λ value, fold_left advance more value)) slot Φ.
  Proof.
    iIntros "Htrack Hk".
    iDestruct (extend_tracking _ _ _ _ _ more with "Htrack") as (old) "[Hs Hclose]".
    iApply (run_edit with "Hs"). iIntros "Hs". by iApply "Hk"; iApply "Hclose".
  Qed.

  Lemma realize_edit f : realizable (ghost_edit f).
  Proof.
    iIntros (slot Φ) "H". iDestruct "H" as (old) "[Hs H]".
    iMod (ghost_var_update (f old) with "Hs") as "Hs". iExists tt. by iApply "H".
  Qed.

  Definition assign : binding Σ (gname * V) unit.
  Proof.
    refine {| run := λ args, run (ghost_edit (λ _, args.2)) args.1 |}.
    iIntros (args Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_assign : realizable assign.
  Proof. intros [slot value] Φ. apply (realize_edit (λ _, value) slot). Qed.
End Ghost.
