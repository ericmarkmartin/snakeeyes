From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Truth Condition
  Indexed SequenceStorage GraphCollection GraphList GraphSigned SignedScript GraphSize
  AppendLength AppendTruth GuardedAppend.
From SnakeEyes.Iris Require Import Contract Ownership Methods Publication GraphList GraphMeasure GraphSize
  GraphCondition GraphListExample GraphSignedExample AppendLength AppendLengthExample
  AppendTruth.

Local Notation state := (queue_state nat).
Local Notation enabled flag := (λ (_ : state) (_ : nat), flag).
Local Notation row := GraphSignedExample.derived.
Local Ltac known_row := split; [done|discriminate].

Section Traces.
  Variable m : Z.
  Variable reported : length_value m.
  Local Notation guard flag := (GuardedAppend.action config profile m reported (enabled flag)).
  Local Notation ask := (Runtime.AppendTruth.test config profile m reported (enabled true)).

  Lemma both :
    effect_at (guard true true 8) one (Returned (length_Z reported)) three.
  Proof.
    exact (true_branch config profile m reported (enabled true) one 8 row [5]
      ltac:(known_row) eq_refl eq_refl).
  Qed.

  Lemma only_test :
    effect_at (guard true false 8) one (Returned 0%Z) two.
  Proof.
    exact (false_branch config profile m reported (enabled true) one 8 row [5]
      ltac:(known_row) eq_refl eq_refl).
  Qed.

  Lemma storage_test :
    (1 <= m)%Z ->
    effect_at (guard false false 8) one (Returned (length_Z reported)) two.
  Proof.
    intros Hfit.
    exact (inherited_nonempty config profile m reported (enabled false) one 8 row [5]
      ltac:(known_row) eq_refl ltac:(split; [done|exact Hfit])).
  Qed.

  (* The error here is in the length callback. The earlier append is visible. *)
  Lemma second_denied :
    effect_at (guard true true 8) three (Raised 7) four.
  Proof.
    exact (true_branch config profile m reported (enabled true) three 8 row [5;8;8]
      ltac:(known_row) eq_refl eq_refl).
  Qed.

  Lemma first_denied b :
    effect_at (guard true b 8) four (Raised 7) four.
  Proof.
    exact (refused config profile m reported (enabled true) b four 8 row [5;8;8;8]
      ltac:(known_row) eq_refl eq_refl).
  Qed.

  Lemma test_one b : effect_at (ask b 8) one (Returned b) two.
  Proof.
    exact (by_status config profile m reported (enabled true) b one 8 row [5]
      ltac:(known_row) eq_refl).
  Qed.

  Lemma test_two b : effect_at (ask b 8) two (Returned b) three.
  Proof.
    exact (by_status config profile m reported (enabled true) b two 8 row [5;8]
      ltac:(known_row) eq_refl).
  Qed.

  Lemma test_three b : effect_at (ask b 8) three (Returned b) four.
  Proof.
    exact (by_status config profile m reported (enabled true) b three 8 row [5;8;8]
      ltac:(known_row) eq_refl).
  Qed.

  Lemma test_four b : effect_at (ask b 8) four (Raised 7) four.
  Proof.
    exact (by_status config profile m reported (enabled true) b four 8 row [5;8;8;8]
      ltac:(known_row) eq_refl).
  Qed.
End Traces.

Section Resources.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ state}.
  Local Notation active := (GraphList.runtime config).
  Local Notation guard flag := (GuardedAppend.action config profile 7 seven (enabled flag)).
  Local Notation ask flag := (Runtime.AppendTruth.test config profile 7 seven (enabled flag)).
  Local Notation test γ η δ ζ flag :=
    (Iris.AppendTruth.test config profile 7 seven (enabled flag) γ η δ ζ).
  Local Notation returns γ η δ ζ flag :=
    (AppendTruth.realize_test config profile 7 seven (enabled flag) γ η δ ζ).
  Local Notation size := (AppendLength.size config profile 7 seven ObjectSize).
  Local Notation read γ η δ ζ :=
    (GraphSize.read config 7 γ η δ ζ (AppendLength.callbacks config profile 7 seven)
      SignedScript.available (AppendLength.callback config profile 7 seven γ η δ ζ)
      (GraphMeasure.measure config γ η δ ζ 7 ListPayload) ObjectSize).

  Lemma execute γ η δ ζ flag b w answer after :
    effect_at (guard flag b 8) w answer after ->
    root γ 8 -∗ active γ η δ ζ w None ==∗
    root γ 8 ∗ active γ η δ ζ after (pending answer).
  Proof.
    iIntros (Hstep) "Hx Hw".
    iApply (GraphCondition.run_guard config γ η δ ζ (ask flag b) (test γ η δ ζ flag b)
      size (read γ η δ ζ) 8 w answer after (returns γ η δ ζ flag b) (first_returns γ η δ ζ)
      Hstep with "[] [] Hx Hw").
    - iApply AppendTruth.test_contract.
    - iApply first_contract.
  Qed.

  Lemma double :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ four (Some 7) ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (execute γ η δ ζ true true one _ three (both 7 seven) with "Hx Hw") as "[Hx Hw]".
    iMod (execute γ η δ ζ true true three _ four (second_denied 7 seven)
      with "Hx Hw") as "[Hx Hw]".
    iMod (handled γ η δ ζ four 7 with "Hw") as "Hw".
    iMod (execute γ η δ ζ true true four _ four (first_denied 7 seven true)
      with "Hx Hw") as "[Hx Hw]".
    iModIntro. iExists γ,η,δ,ζ. iFrame.
  Qed.

  Lemma indirect (flag : bool) :
    ⊢ |==> ∃ γ η δ ζ,
      ⌜effect_at (guard flag false 8) one (Returned (if flag then 0%Z else 7%Z)) two⌝ ∗
      active γ η δ ζ two None ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    have Hstep : effect_at (guard flag false 8) one
      (Returned (if flag then 0%Z else 7%Z)) two.
    { destruct flag; first apply only_test. exact (storage_test 7 seven ltac:(done)). }
    iMod (execute γ η δ ζ flag false one _ two Hstep with "Hx Hw") as "[Hx Hw]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* False selects the second argument for OR and the first for AND.
     Both borrowed identities remain live while the result roots accumulate. *)
  Lemma operands :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ three None ∗
      root γ 8 ∗ root γ 4 ∗ root γ 4 ∗ root γ 8.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (GraphCondition.pair config γ η δ ζ (ask true false) (test γ η δ ζ true false)
      false 8 4 one _ two (returns γ η δ ζ true false) (test_one 7 seven false)
      with "[] Hx Hy Hw") as "(Hx & Hy & Hor & Hw)"; first iApply AppendTruth.test_contract.
    iMod (GraphCondition.pair config γ η δ ζ (ask true false) (test γ η δ ζ true false)
      true 8 4 two _ three (returns γ η δ ζ true false) (test_two 7 seven false)
      with "[] Hx Hy Hw") as "(Hx & Hy & Hand & Hw)"; first iApply AppendTruth.test_contract.
    iModIntro. iExists γ,η,δ,ζ. iFrame.
  Qed.

  Lemma repeated γ η δ ζ how w answer after :
    effect_at (ask true true 8) w answer after ->
    root γ 8 -∗ active γ η δ ζ w None ==∗
    root γ 8 ∗ success_refs (root γ) (chosen how 8 8 answer) ∗
      active γ η δ ζ after (pending answer).
  Proof.
    iIntros (Hstep) "Hx Hw".
    iApply (GraphCondition.alias config γ η δ ζ (ask true true) (test γ η δ ζ true true)
      how 8 w _ after (returns γ η δ ζ true true) Hstep with "[] Hx Hw").
    iApply AppendTruth.test_contract.
  Qed.

  (* One borrowed reference suffices when the operands alias. Hold on
     to both selected results across an intervening size call and an
     error. The three self-edges in the list are separate from them. *)
  Lemma aliases how :
    ⊢ |==> ∃ γ η δ ζ,
      ⌜effect_at (operand (ask true true) how 8 8) one (Returned 8) two⌝ ∗
      active γ η δ ζ four (Some 7) ∗ root γ 4 ∗ root γ 8 ∗ root γ 8 ∗ root γ 8.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (repeated γ η δ ζ how one _ two (test_one 7 seven true) with "Hx Hw")
      as "(Hx & Hfirst & Hw)".
    iMod (AppendLength.run_size config profile 7 seven γ η δ ζ
      ObjectSize 8 two _ three (next_size 7 seven) with "Hx Hw") as "[Hx Hw]".
    iMod (repeated γ η δ ζ how three _ four (test_three 7 seven true) with "Hx Hw")
      as "(Hx & Hsecond & Hw)".
    iMod (repeated γ η δ ζ how four _ four (test_four 7 seven true) with "Hx Hw")
      as "(Hx & _ & Hw)".
    iModIntro. iExists γ,η,δ,ζ. iSplit; last by destruct how; iFrame.
    iPureIntro. have H := operand_at (ask true true) how 8 8 one _ two (test_one 7 seven true).
    by destruct how.
  Qed.
End Resources.
