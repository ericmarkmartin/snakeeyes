From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  ExecScene ByteScene PublishScene PublishTrace.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition RegisteredStart
  RegisteredResult GraphTransition RegisteredReply CompilerProgram PublishProgram PublishExport.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Iris.ByteExample.

Local Notation pool := CacheScene.pool.
Local Ltac live_identity := first [done|apply check_live_exact; by vm_compute].

Lemma services k : PublishProgram.supported (compiler k) executor table pool.
Proof.
  split; last exact (ByteExample.services Plain).
  constructor.
  - intros path s. destruct k; live_identity.
  - intros [] s. destruct k; live_identity.
  - intros a s. destruct k; live_identity.
  - intros a s. destruct k; live_identity.
  - intros a s. destruct k; live_identity.
Qed.

(* Compilation needs no Python input handles. Only the interpreter
   table is initially held. All code and string occurrences produced
   by the services are accounted for by the execution theorem. *)
Definition initial_roots : gmultiset nat := {[+ table +]}.

Lemma initial_live : rooted pool initial_roots.
Proof.
  intros x. rewrite /initial_roots gmultiset_elem_of_singleton. intros ->. live_identity.
Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (stage * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation pin γ := (root γ table).
  Local Notation store γ η := (CountedTransition.counted γ pool η).
  Local Notation result γ η := (returned γ pool η).

  Lemma begin_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ pin γ ∗ store γ η (initial k) initial_roots None.
  Proof.
    iMod (start_counted pool (initial k) initial_roots CacheScene.closed_pool initial_live)
      as (γ η) "(Hfacts & _ & Hroots & Hs)".
    iEval (rewrite /initial_roots big_sepMS_singleton) in "Hroots".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem retained k :
    ⊢ |==> ∃ γ η, facts γ ∗ pin γ ∗ result γ η initial_roots (outcome k) (final k).
  Proof.
    iMod (begin_case k) as (γ η) "(Hfacts & Hpin & Hw)".
    iMod (PublishExport.execute (compiler k) executor table pool γ η (argument k) (initial k)
      initial_roots (outcome k) (final k) (services k) (recorded k) with "Hpin Hw")
      as "[Hpin Hr]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Definition finished k :=
    (∃ γ η, facts γ ∗ pin γ ∗ store γ η
      (close cache (outcome k) (final k)) initial_roots (pending (outcome k)))%I.

  Theorem closed k : ⊢ |==> finished k.
  Proof.
    iMod (retained k) as (γ η) "(Hfacts & Hpin & Hout)".
    iMod (release_root cache γ pool η initial_roots (outcome k) (final k)
      with "Hout") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Cases.
