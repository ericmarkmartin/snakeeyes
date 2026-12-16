From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  CacheScene CacheSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap GraphTransition
  CountedTransition RegisteredReply RegisteredCache CacheExecution.

Lemma entry_live slot : available pool (value slot).
Proof. destruct slot; first done. all: apply check_live_exact; by vm_compute. Qed.

Lemma cached_entry direct : ready pool id (query callbacks direct).
Proof.
  intros [d x] [k slot seen switched events].
  rewrite /callbacks /inspect_table /=. destruct (Nat.eqb x name); last done.
  destruct k; try exact (entry_live slot).
  - apply check_live_exact. by vm_compute.
  - destruct seen; last exact (entry_live slot). apply check_live_exact. by vm_compute.
Qed.

Lemma supported_scene : supported callbacks pool.
Proof.
  repeat apply conj.
  - intros s. rewrite /callbacks /current /=.
    destruct (redirected s); apply check_live_exact; by vm_compute.
  - apply cached_entry.
  - intros x [k slot seen switched events].
    destruct k; first [done|apply check_live_exact; by vm_compute].
  - intros x [k slot seen switched events].
    destruct k; first [done|apply check_live_exact; by vm_compute].
  - intros x [k slot seen switched events].
    destruct k; first [done|apply check_live_exact; by vm_compute].
  - intros x [k slot seen switched events].
    destruct k; apply check_live_exact; by vm_compute.
Qed.

Definition initial_roots : gmultiset nat := {[+ name +]}.
Lemma initial_live : rooted pool initial_roots.
Proof. intros x. rewrite /initial_roots gmultiset_elem_of_singleton. intros ->. exact live_name. Qed.

Section Fixture.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation state γ η := (counted γ pool η).

  Lemma begin_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ name ∗ state γ η (start k) initial_roots None.
  Proof.
    iMod (bootstrap_graph pool initial_roots closed_pool initial_live) as (γ)
      "([Hs Hfacts] & _ & Hname)".
    iEval (rewrite /initial_roots big_sepMS_singleton) in "Hname".
    iMod (ghost_var_alloc (start k,(None : option nat))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hfacts Hname". by iFrame.
  Qed.

  (* Start with just the key. Even for the alias schedule, every hit
     must account for all temporary occurrences to recover this state. *)
  Theorem run_case k :
    ⊢ |==> ∃ γ η z, facts γ ∗ finished pool γ η name initial_roots (reply k) (final k) z.
  Proof.
    iMod (begin_case k) as (γ η) "(Hfacts & Hname & Hw)".
    iMod (execute callbacks pool γ η name (start k) initial_roots (reply k) (final k)
      supported_scene (recorded k) with "Hname Hw") as (z) "H".
    iModIntro. iExists γ,η,z. by iFrame.
  Qed.
End Fixture.
