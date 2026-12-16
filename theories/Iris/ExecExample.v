From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph CacheProgram
  ModuleMetadata ExecProgram ExecScene ExecTrace.
From SnakeEyes.Iris Require Import Ownership Collection Tracing LoanFrame CountedTransition
  RegisteredStart RegisteredInputs RegisteredResult GraphTransition RegisteredReply
  ModuleMetadata NamespaceProgram ExecProgram.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Iris.CacheExample.

Local Notation pool := CacheScene.pool.
Local Ltac live_identity := first [done|apply check_live_exact; by vm_compute].

Lemma support_setup : NamespaceProgram.supported initialize table pool.
Proof.
  constructor.
  - split; first done. split.
    + intros route a s. exact (CacheExample.entry_live (slot s)).
    + split.
      * intros n s. change (GraphTransition.available pool (target Some (allocate n s).1)).
        unfold allocate. destruct (_ && _); live_identity.
      * split; [exact initializes|done].
  - split.
    + intros route a [k slot created found chosen events]. destruct k; live_identity.
    + by intros old other s _ Hother.
  - exact readable.
  - intros s obj d. change (ExecScene.dictionary s obj = Some d -> live pool d).
    unfold ExecScene.dictionary. destruct (_ && _); last discriminate. intros [= <-]. live_identity.
  - intros d [k slot created found chosen events]. destruct k; live_identity.
  - intros d [k slot created found chosen events]. destruct k; live_identity.
Qed.

Lemma services : supported operations table pool.
Proof.
  constructor.
  - exact support_setup.
  - live_identity.
  - intros s co _. change (live pool (if resolved s then new_path else old_path)).
    destruct (resolved s); live_identity.
  - intros [] [k slot created found chosen events]. destruct k; live_identity.
  - intros a [k slot created found chosen events]. destruct k; live_identity.
  - intros a [k slot created found chosen events]. destruct k; live_identity.
  - intros n s. live_identity.
Qed.

Definition initial k := request_roots {[+ table +]} (argument k).

Lemma initial_live k : rooted pool (initial k).
Proof.
  apply request_live.
  - intros x. rewrite gmultiset_elem_of_singleton. intros ->. live_identity.
  - destruct k; live_identity.
  - destruct k; live_identity.
  - destruct k; live_identity.
  - destruct k; live_identity.
Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_varG Σ (stage * option nat)}.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation store γ η := (CountedTransition.counted γ pool η).
  Local Notation result γ η := (returned γ pool η).
  Definition caller γ k := kept (root γ table) (input (root γ)) (argument k).

  Lemma begin_case k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ k ∗ store γ η (start k) (initial k) None.
  Proof.
    iMod (start_counted pool (start k) (initial k) CacheScene.closed_pool (initial_live k))
      as (γ η) "(Hfacts & _ & Hroots & Hs)".
    iEval (rewrite /initial request_split big_sepMS_singleton) in "Hroots".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  (* Return the graph result while all supplied arguments remain
     independently held. This includes three occurrences of key in
     the alias case, with yet another one in the result. *)
  Theorem retained k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ k ∗
      result γ η (initial k) (outcome k) (final k).
  Proof.
    iMod (begin_case k) as (γ η) "(Hfacts & Hcaller & Hw)".
    iMod (ExecProgram.execute operations table pool γ η (argument k) (start k)
      (initial k) (outcome k) (final k) services (recorded k) with "Hcaller Hw")
      as "[Hcaller Hout]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem closed k :
    ⊢ |==> ∃ γ η, facts γ ∗ caller γ k ∗
      store γ η (close cache (outcome k) (final k)) (initial k) (pending (outcome k)).
  Proof.
    iMod (retained k) as (γ η) "(Hfacts & Hcaller & Hout)".
    iMod (release_root cache γ pool η (initial k) (outcome k) (final k) with "Hout") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Cases.
