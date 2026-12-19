From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ExtendedStages
  ExtendedLedger ExtendedProgram CheckedProgram.
From SnakeEyes.Iris Require Import Ownership Loan Realization Collection CountedTransition
  RegisteredReply RegisteredRequired RegisteredResult PrivateReply ExtendedInputs
  ExtendedProgram.

Section Program.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Variable explain : S -> Id * S.
  Local Notation checked := (CheckedProgram.public c explain).
  Local Notation counted := (CheckedProgram.counted c explain).
  Local Notation basis := (Runtime.ExtendedProgram.public c).
  Local Notation linked := (Runtime.ExtendedProgram.counted c).
  Local Notation safe := (ExtendedProgram.supported c pool).
  Local Notation available := (RegisteredRequired.ready pool explain).
  Local Notation account := (track_evaluate basis linked (ExtendedProgram.linked c)).
  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.

  Section Implementation.
    Variable γ : object_names.
    Variable η : gname.
    Variable borrow : request Id -> iProp Σ.
    Local Notation hold := (root γ).
    Local Notation base := (ExtendedProgram.entry c pool γ η).

    Definition entry := RegisteredRequired.entry γ pool η explain base.

    Lemma realize : realizable entry.
    Proof. apply RegisteredRequired.realize,ExtendedProgram.realize. Qed.

    Theorem implement : safe -> available ->
      ⊢ loan_operation (registered γ pool η) borrow hold counted entry.
    Proof.
      intros Hsafe Herr. iApply (RegisteredRequired.implement γ pool η explain
        base borrow (evaluate linked) Herr).
      iApply (ExtendedProgram.implement c pool γ η borrow Hsafe).
    Qed.

    Theorem hidden : safe -> available ->
      ⊢ loan_operation (private_roots γ pool η) borrow hold checked entry.
    Proof.
      intros Hsafe Herr. iApply (RegisteredRequired.hidden γ pool η explain
        base borrow (evaluate linked) (evaluate basis) account Herr).
      iApply (ExtendedProgram.implement c pool γ η borrow Hsafe).
    Qed.

    Lemma execute x s rs out t :
      safe -> available -> CheckedProgram.run c explain x s = (out,t) ->
      borrow x -∗ CountedTransition.counted γ pool η s rs None ==∗
        borrow x ∗ RegisteredResult.returned γ pool η rs out t.
    Proof.
      iIntros (Hsafe Herr Hrun) "Ha Hw".
      iApply (RegisteredRequired.execute γ pool η explain base borrow
        (evaluate linked) (evaluate basis) account x _ s rs out t Herr
        (ExtendedProgram.realize c pool γ η) (ExtendedProgram.run_ok c x) Hrun with "[] Ha Hw").
      iApply (ExtendedProgram.implement c pool γ η borrow Hsafe).
    Qed.
  End Implementation.

  Local Notation caller γ := (ExtendedInputs.resources (root γ)).
  Local Notation release := (Runtime.ExtendedVectorProgram.drop (storage c)).
  Local Notation facts γ := (group_facts γ (records pool)).

  Definition kept x out t :=
    (∃ γ η,facts γ ∗ caller γ x ∗
      RegisteredResult.returned γ pool η (occurrences x) out t)%I.

  Definition released x out t :=
    (∃ γ η,facts γ ∗ caller γ x ∗ CountedTransition.counted γ pool η
      (close_with release out t) (occurrences x) (pending out))%I.

  Theorem retain x s out t :
    heap_closed pool -> rooted pool (occurrences x) ->
    safe -> available -> CheckedProgram.run c explain x s = (out,t) ->
    ⊢ |==> kept x out t.
  Proof.
    iIntros (Hclosed Hlive Hsafe Herr Hrun).
    iMod (ExtendedInputs.start pool s x Hclosed Hlive) as (γ η) "(Hfacts & Ha & Hw)".
    iMod (execute γ η (caller γ) x s (occurrences x) out t Hsafe Herr Hrun
      with "Ha Hw") as "[Ha Hr]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Theorem close x out t : kept x out t ==∗ released x out t.
  Proof.
    iIntros "H". iDestruct "H" as (γ η) "(Hfacts & Ha & Hr)".
    iMod (release_with γ pool η release _ _ _ with "Hr") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Program.
