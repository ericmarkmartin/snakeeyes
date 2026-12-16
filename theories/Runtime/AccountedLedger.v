From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram CacheProgram
  Ledger CacheLedger Accounted.

Section Accounting.
  Context {S A : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Variable take : option Id.
  Variable give : A -> option Id.
  Variable action : effect W A Id.
  Variable f : EffectProgram.program S A Id.

  (* Reuse a deterministic accounting theorem as either side of a
     larger relational proof, including a consumed input occurrence. *)
  Theorem track_accounted :
    accounted take give action f ↔
      tracks (register ∅ take) (issued_roots give) (related f) action.
  Proof.
    have Hframe : ∀ rs, rs ⊎ register ∅ take = register rs take.
    { intros rs. destruct take; simpl; multiset_solver. }
    split.
    - intros Hrun s rs out t more. rewrite Hframe frame_register (Hrun s rs out (t,more)).
      unfold related. by split; [intros [-> [= -> ->]]|intros [[-> ->] ->]].
    - intros Htrack s rs out [t more]. specialize (Htrack s rs out t more).
      rewrite Hframe frame_register /related in Htrack. rewrite Htrack.
      by split; [intros [[-> ->] ->]|intros [-> [= -> ->]]].
  Qed.
End Accounting.
