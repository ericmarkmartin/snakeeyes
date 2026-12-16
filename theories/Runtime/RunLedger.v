From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Ledger CacheLedger
  CacheProgram Accounted AccountedLedger.

(* A deterministic runner fixes the exact counted post-state on an
   arbitrary frame once the plain and counted relations correspond. *)
Section Runner.
  Context {S A : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Variable take : option Id.
  Variable give : A -> option Id.
  Variable plain : effect S A Id.
  Variable counted : effect W A Id.
  Variable run : EffectProgram.program S A Id.
  Hypothesis accounting : tracks (register ∅ take) (issued_roots give) plain counted.
  Hypothesis execution : implements plain run.

  Lemma accounted_run : accounted take give counted run.
  Proof.
    apply (proj2 (track_accounted _ _ _ _)). intros s rs out t more.
    by rewrite accounting (execution s out t).
  Qed.

  Theorem exact_run s rs out t :
    run s = (out,t) ->
    ∀ r after,counted (s,register rs take) r after ↔
      r = out ∧ after = (t,register rs (issued give out)).
  Proof.
    intros Hrun r after. by rewrite (accounted_run s rs r after) Hrun.
  Qed.
End Runner.
