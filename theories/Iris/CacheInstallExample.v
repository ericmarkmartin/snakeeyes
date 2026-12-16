From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph
  CacheProgram CacheBuilder CacheInstallScene CacheInstallChecks.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap GraphTransition
  CountedTransition RegisteredReply CacheInsert BuilderBytes BuilderExecute.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Iris.CacheExample.

Local Notation pool := CacheScene.pool.
Local Notation table := CacheScene.primary.

Lemma query_ready route : ready pool id (query lookups route).
Proof.
  intros [d key] [k slot built history]. rewrite /lookups /probe /=.
  destruct (Nat.eqb key CacheScene.name); last done.
  destruct k; try exact (CacheExample.entry_live slot). apply check_live_exact. by vm_compute.
Qed.

Lemma allocation_ready : ready pool Some build.
Proof.
  intros key s. unfold build. destruct (can_build key s); apply check_live_exact; by vm_compute.
Qed.

Lemma write_ready : ready pool (λ _,None) write.
Proof.
  intros arg s. unfold write. destruct (plan s); try done. apply check_live_exact. by vm_compute.
Qed.

Lemma name_ready : ready pool Some decode.
Proof.
  intros bytes s. unfold decode.
  case_bool_decide; first exact CacheScene.live_name.
  case_bool_decide; last by apply check_live_exact; vm_compute.
  destruct (fail_bad s); apply check_live_exact; by vm_compute.
Qed.

Lemma services : supported operations table pool.
Proof.
  split.
  - split; first done. split; first exact query_ready. split; first exact allocation_ready.
    split; [exact initialized|exact write_ready].
  - split; [exact name_ready|exact decoded].
Qed.

Definition roots : gmultiset nat := {[+ table +]}.

Lemma table_live : rooted pool roots.
Proof.
  intros x. rewrite /roots gmultiset_elem_of_singleton. intros ->.
  apply check_live_exact. by vm_compute.
Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation state γ η := (counted γ pool η).

  (* The interpreter's table is the sole initial root. The key is
     decoded by this call. Even when the mapping itself is returned by
     lookup, there is no second table capture. *)
  Lemma start_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ table ∗ state γ η (start k) roots None.
  Proof.
    iMod (bootstrap_graph pool roots CacheScene.closed_pool table_live) as (γ)
      "([Hs Hfacts] & _ & Htable)".
    iEval (rewrite /roots big_sepMS_singleton) in "Htable".
    iMod (ghost_var_alloc (start k,(None : option nat))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hfacts Htable". by iFrame.
  Qed.

  Theorem run_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ table ∗
      state γ η (closing operations (outcome k) (final k)) roots (pending (outcome k)).
  Proof.
    iMod (start_case k) as (γ η) "(Hfacts & Htable & Hw)".
    iMod (run_closed operations table pool γ η (input k) (start k) roots
      (outcome k) (final k) services (recorded k) with "[Htable Hw]") as "H".
    { by iFrame. }
    iModIntro. iExists γ, η. by iFrame.
  Qed.
End Cases.
