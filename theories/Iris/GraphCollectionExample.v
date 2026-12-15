From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  SequenceProducts ArrayResize HintExample ArrayDrainExample ArraySchedule
  GraphCollection GraphCollectionAPI Remainder GraphCollectionExample.
From SnakeEyes.Iris Require Import Ownership GraphBootstrap SequenceStorage
  GraphCollection GraphCollectionAPI GraphCollectionDrop GraphRemainder.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Local Notation count := (GraphCollection.count cfg).
  Local Notation source := ({[+ 4 +]} : gmultiset nat).
  Local Notation tuple γ η := (published γ η 8 1 (fresh_header ops TuplePayload)
      TuplePayload sample).
  Local Notation listed γ η := (published γ η 9 1 (fresh_header ops ListPayload)
      ListPayload []).

  Lemma initialize xs addresses :
    safe cfg (start xs addresses) -> items_live (graph (start xs addresses)) xs ->
    ⊢ |==> ∃ γ η δ ζ, count γ η δ ζ (start xs addresses) source None ∗ root γ 4.
  Proof.
    iIntros (Hsafe Hitems).
    iMod (bootstrap_graph initial source closed) as (γ) "([Hs _] & _ & Hx)".
    { intros x. rewrite gmultiset_elem_of_singleton. intros ->.
      exact (source_live cfg _ Hsafe). }
    iMod (new_sequence_store with "Hs") as (η) "Hs".
    iMod (QueueSchedule.start γ η _ source xs Hitems with "Hs") as "Hs".
    iMod (ghost_var_alloc (None : option nat)) as (δ) "He".
    iMod (ghost_var_alloc (start xs addresses)) as (ζ) "Hw".
    iEval (rewrite big_sepMS_singleton) in "Hx". iModIntro.
    iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma two_snapshots :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ last ((source ⊎ {[+ 8 +]}) ⊎ {[+ 9 +]}) None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 9 ∗ tuple γ η ∗ listed γ η.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (perform cfg γ η δ ζ source incoming Available one TuplePayload with "Hw")
      as "(Hw & Hy & Hfirst & _)".
    iMod (perform cfg γ η δ ζ (source ⊎ {[+ 8 +]}) mid Available one ListPayload with "Hw")
      as "(Hw & Hz & Hsecond & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* The composed client releases eight. Its reference no longer
     occurs in the caller multiset, and both payloads remain visible
     until a separate graph collection. *)
  Lemma one_result :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ last (source ⊎ {[+ 9 +]}) None ∗
      root γ 4 ∗ root γ 9 ∗ tuple γ η ∗ listed γ η.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (exact_roots cfg γ η δ ζ Available one source incoming with "Hw")
      as "(Hw & Hy & [Hfirst _] & Hsecond & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma failed_second :
    ⊢ |==> ∃ γ η δ ζ, count γ η δ ζ alone source (Some 7) ∗ root γ 4 ∗ tuple γ η.
  Proof.
    iMod (initialize sample [8] small_ready live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (exact_roots cfg γ η δ ζ Available one source small with "Hw")
      as "(Hw & _ & [Hfirst _] & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma late_resize :
    ⊢ |==> ∃ γ η δ ζ, count γ η δ ζ mid source (Some 6) ∗ root γ 4 ∗ tuple γ η.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (exact_roots cfg γ η δ ζ (Retire Trim) three source incoming with "Hw")
      as "(Hw & _ & [Hfirst _] & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* Clearing the exception consumes its indicator root. The queued
     occurrence with the same identity survives and enters the tuple. *)
  Lemma clear_and_retry :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ recovered (source ⊎ {[+ 8 +]}) None ∗ root γ 4 ∗ root γ 8 ∗
      published γ η 8 1 (fresh_header ops TuplePayload) TuplePayload [4;6].
  Proof.
    iMod (initialize repeated [8;9] (pair_ready repeated) live_repeated) as (γ η δ ζ) "[Hw Hx]".
    iMod (perform cfg γ η δ ζ source interrupted (Retire Grow) one ListPayload with "Hw")
      as "(Hw & _ & _)".
    iMod (GraphCollection.clear cfg γ η δ ζ source remaining 6 with "Hw") as "Hw".
    iMod (perform cfg γ η δ ζ source remaining Available one TuplePayload with "Hw")
      as "(Hw & Hy & Hpub & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Cases.
