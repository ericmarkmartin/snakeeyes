From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  Compilation CompilerModes CompilerScene CompilerTrace.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition RegisteredStart
  RegisteredResult GraphTransition RegisteredReply ScalarLoan.
Require SnakeEyes.Iris.CompilerProgram SnakeEyes.Iris.CompilerAgreement.
Require SnakeEyes.Runtime.CacheScene.

Local Notation pool := CacheScene.pool.
Local Ltac live_identity := first [done|apply check_live_exact; by vm_compute].

(* Availability is proved for all service inputs, including those
   not used by the thirteen concrete traces. *)
Lemma safe : CompilerAgreement.supported services pool.
Proof.
  intros mode. constructor.
  - intros raw [p a b es]. destruct (decoded raw) eqn:Hd;
      change (available pool (target Some (read raw (Scene p a b es)).1));
      unfold read; rewrite Hd; destruct p; live_identity.
  - intros [] [p a b es]. destruct mode; [destruct p|]; live_identity.
  - intros arg [p a b es]. destruct p; live_identity.
  - intros arg [p a b es]. destruct mode; [destruct p|]; live_identity.
  - intros arg [p a b es]. destruct mode as [k|]; last live_identity.
    destruct k; last live_identity. all: destruct p,a; live_identity.
Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation store γ η := (CountedTransition.counted γ pool η).

  Definition finished k :=
    (∃ γ η, facts γ ∗ store γ η (complete k) ∅ (pending (outcome k)))%I.

  Theorem retained k :
    ⊢ |==> ∃ γ η, facts γ ∗ returned γ pool η ∅ (outcome k) (final k).
  Proof.
    iMod (start_empty pool (begin k) CacheScene.closed_pool) as (γ η) "[Hfacts Hw]".
    iMod (CompilerProgram.execute (CompilerModes.select services (request k)) pool γ η scalar
      (arguments k) (begin k) ∅ (outcome k) (final k) (safe _) (recorded k) with "[] Hw")
      as "[_ Hr]"; first done.
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Lemma balance k :
    close_with (CompilerModes.drop services) (outcome k) (final k) = complete k.
  Proof. exact (CompilerTrace.retired k). Qed.

  Theorem closed k : ⊢ |==> finished k.
  Proof.
    iMod (retained k) as (γ η) "[Hfacts Hr]".
    iMod (release_with γ pool η (CompilerModes.drop services) ∅ (outcome k) (final k)
      with "Hr") as "Hw".
    iEval (rewrite balance) in "Hw". iModIntro. iExists γ,η. by iFrame.
  Qed.
End Cases.
