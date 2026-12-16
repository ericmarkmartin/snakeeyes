From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  CacheScene ImportSurface ImportScene ByteImportRunner ByteImportScene ByteImportSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap CountedTransition
  RegisteredReply RegisteredResult ImportExample ByteImportRunner.
Require SnakeEyes.Iris.ImportLedger.

Lemma hooks_ready k : ImportLedger.supported (callbacks (fixture k)) pool.
Proof.
  destruct k; try exact complete.
  all: split; [exact cache_live|split; [exact audited|]].
  all: intros key s; apply check_live_exact; by vm_compute.
Qed.

Lemma decoder_ready k : ready pool Some (decode k).
Proof.
  intros bytes s. unfold decode.
  case_bool_decide; first exact live_name.
  destruct (bool_decide (bytes = invalid) && repaired k); first exact live_name.
  apply check_live_exact. by vm_compute.
Qed.

Lemma available k : supported (fixture k) pool.
Proof. exact (conj (hooks_ready k) (conj (decoder_ready k) (correct k))). Qed.

Section Fixture.
  Context `{!objectsG Σ nat, !ghost_varG Σ (ImportScene.state * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation graph γ η := (counted γ pool η).

  (* The input is a C string. No Python object root is required to
     begin this computation. On failure the indicator owns the error. *)
  Lemma start_empty k :
    ⊢ |==> ∃ γ η, facts γ ∗ graph γ η (initial k) ∅ None.
  Proof.
    have Hempty : rooted pool ∅ by intros x; rewrite gmultiset_elem_of_empty; done.
    iMod (bootstrap_graph pool ∅ closed_pool Hempty) as (γ) "([Hs Hfacts] & _ & _)".
    iMod (ghost_var_alloc (initial k,(None : option nat))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hfacts". by iFrame.
  Qed.

  Lemma run_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ returned γ pool η ∅ (ByteImportSchedule.answer k) (delivered k).
  Proof.
    iMod (start_empty k) as (γ η) "[Hfacts Hstate]".
    iMod (execute (fixture k) pool γ η (input k) (initial k) ∅ (ByteImportSchedule.answer k) (delivered k)
      (available k) (recorded k) with "Hstate") as "Hr".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem closed_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ graph γ η (closed k) ∅ (pending (ByteImportSchedule.answer k)).
  Proof.
    iMod (run_case k) as (γ η) "[Hfacts Hr]".
    iMod (release_root (cache_ops (callbacks (fixture k))) γ pool η
      ∅ (ByteImportSchedule.answer k) (delivered k) with "Hr") as "Hstate".
    iModIntro. iExists γ,η. iFrame "Hfacts". rewrite -release_recorded. iExact "Hstate".
  Qed.
End Fixture.
