From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  CacheScene HookBody HookProgram ReloadProgram ReloadScene ReloadSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition
  RegisteredReply RegisteredStart RegisteredResult RegisteredReload ReloadRunner.
Require SnakeEyes.Iris.RegisteredCache SnakeEyes.Iris.RegisteredHook.

Lemma table_ready k direct : ready pool id (query (cache k) direct).
Proof.
  intros [table x] [slot present events]. cbn [cache query lookup installed].
  unfold lookup. simpl. destruct (Nat.eqb x name).
  - destruct present; last done. destruct k; apply check_live_exact; by vm_compute.
  - destruct slot; first done. all: apply check_live_exact; by vm_compute.
Qed.

Lemma lookup_ready k : RegisteredCache.supported (cache k) pool.
Proof.
  repeat apply conj.
  - intros s. apply check_live_exact. by vm_compute.
  - apply table_ready.
  - intros x s. destruct k; first [done|apply check_live_exact; by vm_compute].
  - by intros x s.
  - by intros x s.
  - intros x s. apply check_live_exact. by vm_compute.
Qed.

Lemma imports_ready k : RegisteredHook.supported (hooks k) pool.
Proof.
  repeat apply conj.
  - intros [] s. apply check_live_exact. by vm_compute.
  - intros [] s. apply check_live_exact. by vm_compute.
  - intros x s. apply check_live_exact. by vm_compute.
  - intros x s. apply check_live_exact. by vm_compute.
  - intros x s. apply check_live_exact. by vm_compute.
  - intros a s. apply check_live_exact. by vm_compute.
  - intros a s. cbn [hooks request]. unfold import_request.
    destruct (Nat.eqb (key a) name); destruct k; apply check_live_exact; by vm_compute.
  - intros s. apply check_live_exact. by vm_compute.
  - apply table_ready.
  - intros x s. apply check_live_exact. by vm_compute.
Qed.

Lemma supported_case k : supported (fixture k) pool.
Proof.
  split; first apply lookup_ready. split; first apply imports_ready. split.
  - intros x s. apply check_live_exact. by vm_compute.
  - intros a s. destruct k; apply check_live_exact; by vm_compute.
Qed.

Definition roots x : gmultiset nat := {[+ interned +]} ⊎ {[+ x +]}.
Lemma module_live k : live pool (obj k).
Proof. destruct k; apply check_live_exact; by vm_compute. Qed.
Lemma key_live : live pool name.
Proof. apply check_live_exact. by vm_compute. Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (state * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation store γ η := (counted γ pool η).
  Local Notation pair γ x := (root γ interned ∗ root γ x)%I.
  Local Notation answer γ η := (returned γ pool η).

  Lemma begin_case k x :
    live pool x -> ⊢ |==> ∃ γ η, facts γ ∗ pair γ x ∗ store γ η (start k) (roots x) None.
  Proof.
    iIntros (Hlive). have Hroots : rooted pool (roots x).
    { intros y. rewrite /roots gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
      intros [-> | ->]; last done. apply check_live_exact. by vm_compute. }
    iMod (start_counted pool (start k) (roots x) closed_pool Hroots)
      as (γ η) "(Hfacts & _ & Hroots & Hs)".
    iEval (rewrite /roots big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem run_direct k :
    ⊢ |==> ∃ γ η, facts γ ∗ pair γ (obj k) ∗
      answer γ η (roots (obj k)) (outcome k) (final k).
  Proof.
    iMod (begin_case k _ (module_live k)) as (γ η) "(Hfacts & Hpair & Hs)".
    iMod (execute (fixture k) pool γ η (obj k) (start k) (roots (obj k)) (outcome k) (final k)
      (supported_case k) (recorded k) with "Hpair Hs") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem run_composed k :
    ⊢ |==> ∃ γ η, facts γ ∗ pair γ name ∗
      answer γ η (roots name) (response k) (delivered k).
  Proof.
    iMod (begin_case k _ key_live) as (γ η) "(Hfacts & Hpair & Hs)".
    iMod (execute_both (fixture k) pool γ η name (start k) (roots name) (response k)
      (delivered k) (supported_case k) (recorded_both k) with "Hpair Hs") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem close_composed k :
    ⊢ |==> ∃ γ η, facts γ ∗ pair γ name ∗ store γ η
      (close (cache k) (response k) (delivered k)) (roots name) (pending (response k)).
  Proof.
    iMod (run_composed k) as (γ η) "(Hfacts & Hpair & Hr)".
    iMod (release_root (cache k) γ pool η (roots name) (response k) (delivered k)
      with "Hr") as "Hs". iModIntro. iExists γ,η. by iFrame.
  Qed.
End Cases.
