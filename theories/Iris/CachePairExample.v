From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph
  CacheProgram CacheBuilder CachePairScene CachePairChecks.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap GraphTransition
  CountedTransition RegisteredReply CacheInsert CachePair.
Require SnakeEyes.Runtime.CacheInstallScene SnakeEyes.Runtime.CacheScene SnakeEyes.Iris.CacheExample SnakeEyes.Iris.CacheInstallExample.

Local Notation pool := CacheScene.pool.
Local Notation table := CacheScene.primary.

Lemma ready_lift {A B} item (op : A -> CacheInstallScene.scene -> api_result B nat * CacheInstallScene.scene) :
  ready pool item op -> ready pool item (lift op).
Proof. intros Hok a s. exact (Hok a (installation s)). Qed.

Lemma query_ready route : ready pool id (query lookups route).
Proof.
  intros [d x] s. change (query lookups route) with (read route).
  unfold read. cbn [snd]. destruct (Nat.eqb x key).
  - destruct (fails s); last exact (CacheExample.entry_live (CachePairScene.transition s)).
    apply check_live_exact. by vm_compute.
  - exact (CacheInstallExample.query_ready route (d,x) (installation s)).
Qed.

Lemma services : supported operations table pool.
Proof.
  split.
  - split.
    + split; first done. split; first exact query_ready.
      split; first exact (ready_lift Some _ CacheInstallExample.allocation_ready).
      split; [exact initialized|exact (ready_lift (λ _,None) _ CacheInstallExample.write_ready)].
    + split; [exact (ready_lift Some _ CacheInstallExample.name_ready)|exact decoded].
  - split; first by intros; apply check_live_exact; vm_compute.
    split; first exact query_ready. split.
    + intros x s. rewrite /lookups /field /=. destruct (Nat.eqb x key); first done.
      apply check_live_exact. by vm_compute.
    + split; first done. split; first done. intros a s. apply check_live_exact. by vm_compute.
Qed.

Definition roots : gmultiset nat := {[+ table +]} ⊎ {[+ key +]}.

Lemma initial_live : rooted pool roots.
Proof.
  intros x. rewrite /roots gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [-> | ->]; apply check_live_exact; by vm_compute.
Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation state γ η := (counted γ pool η).

  Lemma start_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ key ∗ root γ table ∗ state γ η (start k) roots None.
  Proof.
    iMod (bootstrap_graph pool roots CacheScene.closed_pool initial_live) as (γ)
      "([Hs Hfacts] & _ & Hroots)".
    iEval (rewrite /roots big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iMod (ghost_var_alloc (start k,(None : option nat))) as (η) "Hv".
    iModIntro. iExists γ,η. iDestruct "Hroots" as "[Ht Hk]".
    iFrame "Hfacts Hk Ht". by iFrame.
  Qed.

  Theorem run_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ key ∗ root γ table ∗
      state γ η (close operations (outcome k) (final k)) roots (pending (outcome k)).
  Proof.
    iMod (start_case k) as (γ η) "(Hfacts & Hkey & Htable & Hw)".
    iMod (CachePair.closed operations table pool γ η (input k) key (start k)
      roots (outcome k) (final k) services (recorded k) with "Hkey [Htable Hw]")
      as "[Hkey [Htable Hw]]"; first by iFrame.
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Cases.
