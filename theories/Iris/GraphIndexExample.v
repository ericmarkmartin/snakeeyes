From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  SequenceProducts ArrayResize HintExample ArrayDrainExample ArraySchedule
  GraphCollection GraphCollectionAPI GraphIndex Remainder GraphCollectionExample SnapshotRetirement.
From SnakeEyes.Iris Require Import Ownership GraphBootstrap SequenceStorage
  GraphCollection GraphCollectionAPI GraphCollectionExample GraphSnapshot.

Definition reserve : index_reserve cfg.
Proof.
  refine {| index_id := 6 |}.
  - intros w Hsafe. exact (fault_live cfg w Hsafe Other).
  - reflexivity.
Defined.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Local Notation count := (GraphCollection.count cfg).
  Local Notation source := ({[+ 4 +]} : gmultiset nat).

  Local Notation after := (reclaim (committed cfg incoming ListPayload 8 [9]) 8).
  Local Notation retry := (reclaim (committed cfg remaining ListPayload 8 [9]) 8).

  Lemma duplicate_slot :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ after (source ⊎ {[+ 5 +]}) None ∗ retired γ 8 ∗ root γ 4 ∗ root γ 5.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (exact_roots cfg reserve γ η δ ζ Available one incoming source 1 with "Hw")
      as "(Hw & Hy & Hd)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* The source was also yielded as an item. It now has two external
     roots, and the temporary has none. *)
  Lemma selected_source :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ after (source ⊎ source) None ∗ retired γ 8 ∗ root γ 4 ∗ root γ 4.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (exact_roots cfg reserve γ η δ ζ Available one incoming source 2 with "Hw")
      as "(Hw & Hy & Hd)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma negative :
    ⊢ |==> ∃ γ η δ ζ, count γ η δ ζ after source (Some 6) ∗ retired γ 8 ∗ root γ 4.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (exact_roots cfg reserve γ η δ ζ Available one incoming source (-1)%Z with "Hw")
      as "(Hw & _ & Hd)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* A failed resize leaves [4;6] unread. A lookup at zero must
     report the conversion error despite earlier successful yields. *)
  Lemma interrupted_prefix :
    ⊢ |==> ∃ γ η δ ζ, count γ η δ ζ remaining source (Some 6) ∗ root γ 4.
  Proof.
    iMod (initialize repeated [8;9] (pair_ready repeated) live_repeated) as (γ η δ ζ) "[Hw Hx]".
    iMod (exact_roots cfg reserve γ η δ ζ (Retire Grow) one interrupted source 0 with "Hw")
      as "(Hw & _ & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* The previous exception object is an ordinary item on the retry.
     A valid index produces a root and no indicator. A past-end index
     instead installs exactly one indicator root for that same object. *)
  Lemma selected_exception :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ retry (source ⊎ {[+ 6 +]}) None ∗ retired γ 8 ∗ root γ 4 ∗ root γ 6.
  Proof.
    iMod interrupted_prefix as (γ η δ ζ) "[Hw Hx]".
    iMod (GraphCollection.clear cfg γ η δ ζ source remaining 6 with "Hw") as "Hw".
    iMod (exact_roots cfg reserve γ η δ ζ Available one remaining source 1 with "Hw")
      as "(Hw & Hy & Hd)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma past_end :
    ⊢ |==> ∃ γ η δ ζ, count γ η δ ζ retry source (Some 6) ∗ retired γ 8 ∗ root γ 4.
  Proof.
    iMod interrupted_prefix as (γ η δ ζ) "[Hw Hx]".
    iMod (GraphCollection.clear cfg γ η δ ζ source remaining 6 with "Hw") as "Hw".
    iMod (exact_roots cfg reserve γ η δ ζ Available one remaining source 2 with "Hw")
      as "(Hw & _ & Hd)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Cases.
