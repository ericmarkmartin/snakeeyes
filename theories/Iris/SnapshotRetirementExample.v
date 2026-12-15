From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  SequenceProducts ArrayResize HintExample ArrayDrainExample ArraySchedule
  GraphCollection GraphCollectionAPI Remainder GraphCollectionExample SnapshotRetirement.
From SnakeEyes.Iris Require Import Ownership GraphBootstrap SequenceStorage
  GraphCollection GraphCollectionAPI GraphCollectionDrop GraphRemainder GraphCollectionExample GraphReclaim.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Local Notation count := (GraphCollection.count cfg).
  Local Notation source := ({[+ 4 +]} : gmultiset nat).
  Local Notation listed γ η := (published γ η 9 1 (fresh_header ops ListPayload)
      ListPayload []).
  Local Notation after := (reclaim (committed cfg incoming ListPayload 8 [9]) 8).

  (* A list contains two copies of five. The new reference obtained
     from slot one is the only remaining external occurrence of five. *)
  Lemma repeated_item :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ after (source ⊎ {[+ 5 +]}) None ∗
      retired γ 8 ∗ root γ 4 ∗ root γ 5 ∗
      ⌜live (heap after) 5 /\ contents (storage cfg) ListPayload after 8 = None⌝.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (collect_promoted cfg γ η δ ζ incoming source 8 [9] ListPayload Available one 1 5
      eq_refl eq_refl eq_refl with "Hw") as "(Hw & Hd & Hy & %H)".
    iModIntro. iExists γ,η,δ,ζ. iFrame. iPureIntro. exact (conj (proj1 H) (proj2 (proj2 H))).
  Qed.

  (* The third slot aliases the input. The caller now holds two roots
     for that same identity even after the list has been retired. *)
  Lemma source_item :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ after (source ⊎ source) None ∗ retired γ 8 ∗ root γ 4 ∗ root γ 4.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (collect_promoted cfg γ η δ ζ incoming source 8 [9] ListPayload Available one 2 4
      eq_refl eq_refl eq_refl with "Hw") as "(Hw & Hd & Hy & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* The private tuple is gone. The caller can still use the distinct
     list row and its root from the second conversion. *)
  Lemma result_survives :
    ⊢ |==> ∃ γ η δ ζ,
      count γ η δ ζ (reclaim last 8) (source ⊎ {[+ 9 +]}) None ∗
      retired γ 8 ∗ root γ 4 ∗ root γ 9 ∗ listed γ η ∗
      ⌜contents (storage cfg) ListPayload (reclaim last 8) 9 = Some []⌝.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (collect_temporary cfg γ η δ ζ incoming source 8 [9] Available one
      eq_refl eq_refl with "Hw") as "(Hw & Hd & Hy & Hpub & _)".
    iModIntro. iExists γ,η,δ,ζ. iFrame. iPureIntro. reflexivity.
  Qed.

  Lemma memory_survives :
    ⊢ |==> ∃ γ η δ ζ, count γ η δ ζ (reclaim alone 8) source (Some 7) ∗
      retired γ 8 ∗ root γ 4.
  Proof.
    iMod (initialize sample [8] small_ready live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (collect_temporary cfg γ η δ ζ small source 8 [] Available one
      eq_refl eq_refl with "Hw") as "(Hw & Hd & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma late_error_survives :
    ⊢ |==> ∃ γ η δ ζ, count γ η δ ζ (reclaim mid 8) source (Some 6) ∗
      retired γ 8 ∗ root γ 4.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iMod (collect_temporary cfg γ η δ ζ incoming source 8 [9] (Retire Trim) three
      eq_refl eq_refl with "Hw") as "(Hw & Hd & _)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Cases.
