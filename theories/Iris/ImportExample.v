From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  CacheScene ImportSurface ImportScene ImportSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap
  CountedTransition RegisteredReply RegisteredResult
  ImportResult ImportLedger ImportRunner.
Require SnakeEyes.Iris.CacheExample SnakeEyes.Iris.RegisteredCache.

Lemma lifted {A B} item (op : A -> scene -> api_result B nat * scene) :
  ready pool item op -> ready pool item (lift op).
Proof. intros Hlive a s. exact (Hlive a (cache s)). Qed.

Lemma cache_live : RegisteredCache.supported operations pool.
Proof.
  destruct CacheExample.supported_scene as (Hm & Hq & Hs & Hf & Ht & Hw).
  split; first exact (λ s,Hm (cache s)).
  repeat apply conj.
  - intros b. exact (lifted id _ (Hq b)).
  - exact (lifted id _ Hs).
  - exact (lifted id _ Hf).
  - exact (lifted (λ _,None) _ Ht).
  - exact (lifted Some _ Hw).
Qed.

Lemma audited : ready pool (λ _,None) auditor.
Proof.
  intros key s. unfold auditor. destruct (plan s); first [done|apply check_live_exact; by vm_compute].
Qed.

Lemma loaded : ready pool Some loader.
Proof.
  intros key s. unfold loader. destruct (plan s); try destruct (slot s);
    apply check_live_exact; by vm_compute.
Qed.

Lemma complete : ImportLedger.supported services pool.
Proof. exact (conj cache_live (conj audited loaded)). Qed.

Lemma valid k : plain_name (public services) name (begin_case k).
Proof.
  exists (Metadata.ascii "_snakeeyes_direct"%string).
  split; first exact (direct_name k). split; [discriminate|done].
Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (state * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation store γ η := (counted γ pool η).
  Local Notation roots := CacheExample.initial_roots.

  Lemma start_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ name ∗ store γ η (begin_case k) roots None.
  Proof.
    iMod (bootstrap_graph pool roots closed_pool CacheExample.initial_live) as (γ)
      "([Hs Hfacts] & _ & Hroots)".
    iEval (rewrite /roots big_sepMS_singleton) in "Hroots".
    iMod (ghost_var_alloc (begin_case k,(None : option nat))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hfacts Hroots". by iFrame.
  Qed.

  Theorem run_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ name ∗
      returned γ pool η roots (outcome k) (final k).
  Proof.
    iMod (start_case k) as (γ η) "(Hfacts & Hname & Hw)".
    iMod (execute services pool γ η name (begin_case k) roots (outcome k) (final k)
      complete (recorded k) with "Hname Hw") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Cases.
