From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  CacheScene HookScene HookSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition RegisteredReply
  RegisteredStart RegisteredHook RegisteredResult HookRunner.
Require SnakeEyes.Iris.CacheExample.

Lemma supported_case k : supported (fixture k) pool.
Proof.
  repeat apply conj.
  - intros [] s. destruct k; apply check_live_exact; by vm_compute.
  - intros [] s. destruct k; apply check_live_exact; by vm_compute.
  - intros x s. destruct k; apply check_live_exact; by vm_compute.
  - intros x s. destruct k; apply check_live_exact; by vm_compute.
  - intros x s. destruct k; apply check_live_exact; by vm_compute.
  - intros a s. apply check_live_exact. by vm_compute.
  - intros a s. destruct k; apply check_live_exact; by vm_compute.
  - intros s. apply check_live_exact. by vm_compute.
  - intros direct a s. destruct k; try exact (CacheExample.entry_live (slot s)).
    apply check_live_exact. by vm_compute.
  - intros x s. apply check_live_exact. by vm_compute.
Qed.

Lemma decode_ready : ready pool Some decode.
Proof.
  intros a s. unfold decode. case_bool_decide; apply check_live_exact; by vm_compute.
Qed.

Section Examples.
  Context `{!objectsG Σ nat, !ghost_varG Σ (HookScene.state * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation state γ η := (counted γ pool η).
  Local Notation initial := ({[+ name +]} : gmultiset nat).

  Theorem object_result k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ name ∗ returned γ pool η initial (outcome k) (final k).
  Proof.
    iMod (start_one pool start name closed_pool live_name) as (γ η) "(Hfacts & Hname & Hs)".
    iMod (execute (fixture k) pool γ η name start initial (outcome k) (final k)
      (supported_case k) (recorded k) with "Hname Hs") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem bytes_result b :
    ⊢ |==> ∃ γ η, facts γ ∗ returned γ pool η ∅ (response b) (delivered b).
  Proof.
    iMod (start_empty pool start closed_pool) as (γ η) "[Hfacts Hs]".
    iMod (execute_bytes (fixture (which b)) pool γ η decode (input b) start ∅
      (response b) (delivered b) (supported_case _) decode_ready (bytes_recorded b)
      with "Hs") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  (* The key and the imported object are the same identity. Closing
     the returned occurrence preserves the original name loan. *)
  Theorem alias_closed :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ name ∗
      state γ η (record (final Alias) (Drop name None)) initial None.
  Proof.
    iMod (object_result Alias) as (γ η) "(Hfacts & Hname & Hresult)".
    iMod (release_root (operations Alias) γ pool η initial (outcome Alias) (final Alias)
      with "Hresult") as "Hs".
    iModIntro. iExists γ,η. iFrame "Hfacts Hname". iExact "Hs".
  Qed.
End Examples.
