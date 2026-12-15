From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed LengthHint HintExample
  IteratorProgram SequenceIteratorExample.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership GraphTransition
  HintExample IteratorProgram.

Section Runs.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation runtime := (state (W:=world) γ pool η).
  Local Notation hold := (root γ).

  Lemma run_iterator phase r kind :
    let result := SequenceIteratorExample.execute phase r kind in
    hold Source -∗ runtime [] None ==∗
      hold Source ∗ success_refs hold result.1 ∗ runtime result.2 (pending result.1).
  Proof.
    exact (IteratorProgram.execute γ pool η (plan phase r) pool_live kind Source []).
  Qed.

  Lemma aliased :
    hold Source -∗ runtime [] None ==∗ hold Source ∗
      runtime [Release Target (Some TypeFault); Release Source (Some TypeFault);
        Release Source (Some TypeFault); Report TypeFault; Release Source None;
        Invoke; HintExample.Lookup; Open; Reserve] (Some TypeFault).
  Proof.
    iIntros "Hx Hw".
    iMod (run_iterator Self Alias ListPayload with "Hx Hw") as "[$ [_ $]]". done.
  Qed.

  Lemma list_failure :
    hold Source -∗ runtime [] None ==∗ hold Source ∗
      runtime [Release Target (Some Other); Release Iterator (Some Other);
        Consume 8; HintExample.Lookup; Open; Reserve] (Some Other).
  Proof.
    iIntros "Hx Hw".
    iMod (run_iterator ServiceFails Missing ListPayload with "Hx Hw") as "[$ [_ $]]". done.
  Qed.

  Lemma tuple_failure :
    hold Source -∗ runtime [] None ==∗ hold Source ∗
      runtime [Release Iterator (Some Other); Release Target (Some Other);
        Consume 10; Reserve; HintExample.Lookup; Open] (Some Other).
  Proof.
    iIntros "Hx Hw".
    iMod (run_iterator ServiceFails Missing TuplePayload with "Hx Hw") as "[$ [_ $]]". done.
  Qed.

  Lemma list_success :
    hold Source -∗ runtime [] None ==∗ hold Source ∗ hold Target ∗
      runtime [Release Iterator None; Consume 2; Release Value None;
        Release Method None; Invoke; HintExample.Lookup; Clear TypeFault; Measure; Open; Reserve] None.
  Proof. exact (run_iterator Succeeds Reentered ListPayload). Qed.

  Lemma tuple_success :
    hold Source -∗ runtime [] None ==∗ hold Source ∗ hold Target ∗
      runtime [Release Source None; Consume 10; Reserve; Clear TypeFault;
        Release Method (Some TypeFault); Invoke; HintExample.Lookup; Open] None.
  Proof. exact (run_iterator Self (CallFails TypeFault) TuplePayload). Qed.

  Lemma bootstrap :
    ⊢ |==> ∃ names cell, root names Source ∗ root names Target ∗
      state (W:=world) names pool cell
        [Release Iterator None; Consume 2; Release Value None;
          Release Method None; Invoke; HintExample.Lookup; Clear TypeFault; Measure; Open; Reserve] None.
  Proof.
    iMod (initialize []) as (names cell) "[Hw Hx]".
    iExists names,cell. iApply (IteratorProgram.execute names pool cell
      (plan Succeeds Reentered) pool_live ListPayload Source [] with "Hx Hw").
  Qed.
End Runs.
