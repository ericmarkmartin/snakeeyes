From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph
  CacheScene RemovalScene RemovalProgram.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition
  RegisteredRemoval RecoverySteps.

Lemma supported_case k : supported (cache k) (cleanup k) pool.
Proof.
  split.
  - intros b x s. destruct k; first [done|apply check_live_exact; by vm_compute].
  - by intros old other s _ Hlive.
Qed.

(* The client holds separate references to its key and both exceptions.
   During cleanup one further copy of the original is parked outside the
   pending slot. If deletion raises, the pending slot owns a new copy. *)
Definition initial : gmultiset nat :=
  {[+ name +]} ⊎ {[+ init_error +]} ⊎ {[+ key_error +]}.

Lemma initial_live : rooted pool initial.
Proof.
  intros x. rewrite /initial !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[-> | ->] | ->]; apply check_live_exact; by vm_compute.
Qed.

Lemma old_live : live pool init_error.
Proof. apply check_live_exact. by vm_compute. Qed.

Section Case.
  Context `{!objectsG Σ nat, !ghost_varG Σ (RemovalScene.state * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation hold := root.
  Local Notation state γ η := (CountedTransition.counted γ pool η).
  Local Notation parked := (initial ⊎ {[+ init_error +]}).

  Definition caller γ := (hold γ name ∗ hold γ init_error ∗ hold γ key_error)%I.

  Lemma begin_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ ∗ state γ η (start k) initial (Some init_error).
  Proof.
    iMod (start_raised pool (start k) initial init_error closed_pool initial_live old_live)
      as (γ η) "(Hfacts & _ & Hroots & Hs)".
    iEval (rewrite /initial !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[Hkey Hsaved] Hother]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem performed k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ ∗ state γ η (final k) initial (Some (outcome k)).
  Proof.
    iMod (begin_case k) as (γ η) "(Hfacts & (Hkey & Hprev & Hother) & Hs)".
    iMod (execute (cache k) (cleanup k) pool γ η name init_error (start k) initial
      (outcome k) (final k) (supported_case k) (recorded k) with "Hkey Hs") as "[Hkey Hs]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem staged k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ ∗ hold γ init_error ∗
      state γ η (observed k) parked (pending (inner k)).
  Proof.
    iMod (begin_case k) as (γ η) "(Hfacts & (Hkey & Hprev & Hother) & Hs)".
    iMod (save_step pool γ η (start k) initial init_error with "Hs") as "[Hold Hs]".
    iMod (delete_step (cache k) (cleanup k) pool γ η name (start k) parked
      (inner k) (observed k) (supported_case k) (during k) with "Hkey Hs") as "[Hkey Hs]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Lemma chain_errors γ η :
    hold γ init_error -∗ state γ η (observed HashFailure) parked (Some key_error) ==∗
    state γ η (final HashFailure) initial (Some key_error) ∗
      ⌜context (final HashFailure) = Some (key_error,init_error)⌝.
  Proof.
    iIntros "Hold Hs".
    iMod (finish_step (cleanup HashFailure) pool γ η init_error (Some key_error)
      (observed HashFailure) initial key_error (final HashFailure)
      (proj2 (supported_case HashFailure)) eq_refl with "Hold Hs") as "Hs".
    by iFrame.
  Qed.
End Case.
