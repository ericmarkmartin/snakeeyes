From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  CacheScene HookBody HookProgram NoticeProgram NoticeScene NoticeSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition
  RegisteredStart RegisteredReply RegisteredResult RegisteredNotice.
Require SnakeEyes.Iris.RegisteredHook SnakeEyes.Runtime.ReloadScene.

Local Notation pool := ReloadScene.pool.

Lemma table_ready k direct : ready pool id (query (operations k) direct).
Proof.
  intros [table x] [changed slot events]. cbn [operations query]. unfold probe. simpl.
  destruct (Nat.eqb x warning_key); first (apply check_live_exact; by vm_compute).
  destruct (Nat.eqb x name); last done.
  destruct slot; first done. all: apply check_live_exact; by vm_compute.
Qed.

Lemma imports_ready k : RegisteredHook.supported (hooks k) pool.
Proof.
  repeat apply conj.
  - intros [] s. apply check_live_exact. by vm_compute.
  - intros [] s. apply check_live_exact. by vm_compute.
  - intros x s. apply check_live_exact. by vm_compute.
  - intros x [b slot es]. destruct b; apply check_live_exact; by vm_compute.
  - intros x s. apply check_live_exact. by vm_compute.
  - intros a s. apply check_live_exact. by vm_compute.
  - intros a s. cbn [hooks request]. unfold dispatch.
    destruct (Nat.eqb (key a) warning_key); last (apply check_live_exact; by vm_compute).
    destruct k; apply check_live_exact; by vm_compute.
  - intros s. apply check_live_exact. by vm_compute.
  - apply table_ready.
  - intros x s. apply check_live_exact. by vm_compute.
Qed.

Lemma supported_case k : supported (fixture k) pool.
Proof.
  split; first apply imports_ready. split.
  - intros x s. cbn [fixture decode]. case_bool_decide; apply check_live_exact; by vm_compute.
  - destruct k; cbn [fixture report route available]; try split;
      intros x s; first [done|apply check_live_exact; by vm_compute].
Qed.

Lemma key_live : live pool warning_key.
Proof. apply check_live_exact. by vm_compute. Qed.

Section Examples.
  Context `{!objectsG Σ nat, !ghost_varG Σ (NoticeScene.state * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation initial := ({[+ warning_key +]} : gmultiset nat).
  Local Notation state γ η := (counted γ pool η).

  Theorem reply k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ warning_key ∗
      returned γ pool η initial (outcome k) (final k).
  Proof.
    iMod (start_one pool start warning_key ReloadScene.closed_pool key_live)
      as (γ η) "(Hfacts & Hkey & Hs)".
    iMod (execute (fixture k) pool γ η (input k) start initial (outcome k) (final k)
      (supported_case k) (recorded k) with "Hkey Hs") as "H".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem closed k :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ warning_key ∗
      state γ η (close (operations k) (outcome k) (final k)) initial (pending (outcome k)).
  Proof.
    iMod (reply k) as (γ η) "(Hfacts & Hkey & Hresult)".
    iMod (release_root (operations k) γ pool η initial (outcome k) (final k)
      with "Hresult") as "Hs".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  (* The import reply, the module attribute lookup and display each
     released a library occurrence. The outer import returns another. *)
  Corollary shared_result :
    ⊢ |==> ∃ γ η, facts γ ∗ root γ warning_key ∗ root γ library ∗
      state γ η (final Shared) (initial ⊎ {[+ library +]}) None.
  Proof. by iApply (reply Shared). Qed.
End Examples.
