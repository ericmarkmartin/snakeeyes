From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects EffectProgram CacheProgram RegisteredDrop.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase LengthConversion
  CountedTransition RegisteredReply RegisteredStorage Realization.

Section Drop.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable item : A -> option Id.
  Variable release : A -> option Id -> S -> S.
  Local Notation current := (registered γ pool η).

  Definition step a s err := (tt,release a err s,err).
  Definition entry := counted_step γ pool η step item (λ _,None).

  (* The pending indicator remains independently rooted, including
     when it is also the identity being released. *)
  Theorem implement : ⊢ drop_value_spec current (λ a,accepted_ref (root γ) (item a))
      (EffectProgram.released (RegisteredDrop.counted item release)) entry.
  Proof.
    iIntros "!>" (a err [s rs]) "Ha Hw".
    iDestruct (pending_live γ pool η s rs err with "Hw") as %He.
    iApply (run_counted γ pool η step item (λ _,None) a s rs err _
      with "Hw Ha"); [done|done|].
    iIntros "Hw _". iExists (RegisteredDrop.counted item release a err (s,rs)).
    iSplit; first done. iExact "Hw".
  Qed.

  Lemma realize : realizable entry.
  Proof. apply realize_counted. Qed.

End Drop.

Lemma cache_drop {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}
    (γ : object_names) (pool : object_heap Id) (η : gname)
    (p : CacheProgram.program S Id) :
  entry (Σ:=Σ) γ pool η Some (dispose p) = RegisteredStorage.drop p γ pool η.
Proof. done. Qed.
