From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Length Truth
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphSlot
  GraphList GraphListEdit GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth.
From SnakeEyes.Iris Require Import Contract Effects Ownership Publication Realization RealizeEffects
  Truth GraphList GraphSize StoredTruth GraphTruth GraphMeasure AppendLength
  GraphListExample GraphSignedExample AppendLengthExample AppendTruth.

Local Notation state := (queue_state nat).
Local Notation sq := (AppendLength.callbacks config profile 7 seven).
Local Notation available := SignedScript.available.
Local Notation mp := (AppendLength.mapping config 7).
Local Notation predicate := (AppendTruth.predicate config profile).
Local Notation action b := (AppendTruth.action config profile 7 seven (λ _ _, b)).
Local Notation disabled := (λ (_ : state) (_ : nat), false).
Local Notation ask mapping special :=
  (GraphTruth.truth config 7 sq mapping mp special disabled predicate).
Local Notation unmarked := (λ _ : nat, @None bool).
Local Notation mark b := (λ x : nat, if decide (x = 4) then Some b else None).

Lemma mapping_first :
  effect_at (action false 8) one (Returned true) one.
Proof.
  exact (by_storage config profile 7 seven disabled one 8 GraphSignedExample.derived
    [5] ltac:(split; [done|discriminate]) eq_refl ltac:(done)).
Qed.

Lemma predicate_first :
  effect_at (action true 8) one (Returned false) two.
Proof.
  exact (by_append config profile 7 seven (λ _ _, true) one 8 GraphSignedExample.derived
    [5] ltac:(split; [done|discriminate]) eq_refl).
Qed.

Lemma predicate_failure :
  effect_at (action true 8) four (Raised 7) four.
Proof.
  exact (by_append config profile 7 seven (λ _ _, true) four 8 GraphSignedExample.derived
    [5;8;8;8] ltac:(split; [done|discriminate]) eq_refl).
Qed.

Lemma plain : effect_at (ask available unmarked 4) one (Returned true) one.
Proof.
  exact (GraphTruth.default_at config 7 sq available mp unmarked disabled predicate
    one 4 eq_refl eq_refl eq_refl).
Qed.

Lemma marked b : effect_at (ask available (mark b) 4) one (Returned b) one.
Proof.
  exact (GraphTruth.immediate config 7 sq available mp (mark b) disabled predicate
    one 4 b eq_refl eq_refl).
Qed.

(* A separate installation with no mapping slot reaches the sequence
   method. The same successful return can now change the graph. *)
Lemma sequence_only : effect_at (ask disabled unmarked 8) one (Returned true) two.
Proof.
  apply (GraphTruth.by_count config 7 sq disabled mp unmarked disabled predicate
    SequenceSize one 8 (Returned seven) two eq_refl).
  intros out after.
  rewrite (GraphSize.selected config 7 sq disabled mp SequenceSize SequenceMethod
    one 8 out after eq_refl).
  exact (method_at config profile 7 seven one 8 GraphSignedExample.derived [5] eq_refl _ _).
Qed.

Section Executions.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ state}.
  Local Notation active := (GraphList.runtime config).
  Local Notation count γ η δ ζ := (GraphMeasure.measure config γ η δ ζ 7 ListPayload).
  Local Notation size γ η δ ζ := (AppendLength.callback config profile 7 seven γ η δ ζ).
  Local Notation test γ η δ ζ := (AppendTruth.callback config profile γ η δ ζ).

  Lemma exercise γ η δ ζ special x answer last :
    effect_at (ask available special x) one answer last ->
    root γ x -∗ active γ η δ ζ one None ==∗ root γ x ∗ active γ η δ ζ last (pending answer).
  Proof.
    iIntros (Hstep) "Hx Hw".
    iApply (GraphTruth.execute config 7 γ η δ ζ sq available mp special disabled predicate
      (size γ η δ ζ) (count γ η δ ζ) (test γ η δ ζ) x one answer last
      (AppendLength.realize_callback config profile 7 seven γ η δ ζ)
      (realize_measure config γ η δ ζ 7 ListPayload)
      (AppendTruth.realize_callback config profile γ η δ ζ)
      Hstep with "[] [] [] Hx Hw").
    - iApply sequence_contract.
    - iApply mapping_contract.
    - iIntros "!>" (y w (_ & _ & Hbad)). discriminate.
  Qed.

  Lemma via_sequence γ η δ ζ :
    root γ 8 -∗ active γ η δ ζ one None ==∗ root γ 8 ∗ active γ η δ ζ two None.
  Proof.
    iIntros "Hx Hw".
    iApply (GraphTruth.execute config 7 γ η δ ζ sq disabled mp unmarked disabled predicate
      (size γ η δ ζ) (count γ η δ ζ) (test γ η δ ζ) 8 one (Returned true) two
      (AppendLength.realize_callback config profile 7 seven γ η δ ζ)
      (realize_measure config γ η δ ζ 7 ListPayload)
      (AppendTruth.realize_callback config profile γ η δ ζ)
      sequence_only with "[] [] [] Hx Hw").
    - iApply sequence_contract.
    - iIntros "!>" (x w Hbad). discriminate.
    - iIntros "!>" (x w (_ & _ & Hbad)). discriminate.
  Qed.

  (* Object 4 is interpreted under either a supplied singleton table
     or the default path. Its root remains available to the caller. *)
  Lemma classifications special b :
    effect_at (ask available special 4) one (Returned b) one ->
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ one None ∗ root γ 8 ∗ root γ 4 ∗
        ⌜ask available special 4 one (Returned b) one⌝.
  Proof.
    iIntros (Hstep). iMod AppendLengthExample.setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (exercise γ η δ ζ special 4 _ one Hstep with "Hy Hw") as "[Hy Hw]".
    iModIntro. iExists γ,η,δ,ζ. iFrame. iPureIntro. by apply Hstep.
  Qed.

  Lemma default_case :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ one None ∗ root γ 8 ∗ root γ 4 ∗
      ⌜ask available unmarked 4 one (Returned true) one⌝.
  Proof. exact (classifications unmarked true plain). Qed.

  Lemma singleton_case b :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ one None ∗ root γ 8 ∗ root γ 4 ∗
      ⌜ask available (mark b) 4 one (Returned b) one⌝.
  Proof. exact (classifications (mark b) b (marked b)). Qed.

  Lemma mapping_case :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ two None ∗ root γ 8 ∗ root γ 4 ∗
      ⌜action false 8 one (Returned true) one⌝.
  Proof.
    iMod AppendLengthExample.setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (exercise γ η δ ζ unmarked 8 (Returned true) one mapping_first with "Hx Hw")
      as "[Hx Hw]".
    iMod (AppendLength.run_size config profile 7 seven γ η δ ζ ObjectSize
      8 one (Returned seven) two (first_size 7 seven) with "Hx Hw") as "[Hx Hw]".
    iModIntro. iExists γ,η,δ,ζ. iFrame. iPureIntro. by apply mapping_first.
  Qed.

  Lemma sequence_case :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ two None ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod AppendLengthExample.setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (via_sequence γ η δ ζ with "Hx Hw") as "[Hx Hw]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma predicate_cases :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ four (Some 7) ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod AppendLengthExample.setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (AppendTruth.execute config profile 7 seven (λ _ _, true) γ η δ ζ
      8 one (Returned false) two predicate_first with "Hx Hw") as "[Hx Hw]".
    iMod (AppendLength.run_size config profile 7 seven γ η δ ζ ObjectSize
      8 two (Returned seven) three (next_size 7 seven) with "Hx Hw") as "[Hx Hw]".
    iMod (AppendLength.run_size config profile 7 seven γ η δ ζ SequenceSize
      8 three (Returned seven) four (sequence 7 seven) with "Hx Hw") as "[Hx Hw]".
    iMod (AppendTruth.execute config profile 7 seven (λ _ _, true) γ η δ ζ
      8 four (Raised 7) four predicate_failure with "Hx Hw") as "[Hx Hw]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Executions.
