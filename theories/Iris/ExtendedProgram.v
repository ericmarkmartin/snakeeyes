From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Evaluation CacheProgram
  ExtendedStages ExtendedLedger ExtendedProgram.
From SnakeEyes.Iris Require Import Contract Ownership Loan ResultLoan ScalarLoan
  OperatorPhase CountedTransition RegisteredReply RegisteredBorrow RegisteredOutcome
  RegisteredNullable PrivateReply Realization ExtendedStages.
Require SnakeEyes.Iris.InvocationProgram SnakeEyes.Iris.ExtendedVectorProgram.

Section Program.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Local Notation v := (storage c).
  Local Notation no := (λ _,None).
  Local Notation plain := (evaluate (Runtime.ExtendedProgram.public c)).
  Local Notation observed := (evaluate (Runtime.ExtendedProgram.counted c)).

  Record supported := {
    defaults_ok : ready pool Some (defaults_tuple c);
    builtins_ok : ready pool Some (ExtendedProgram.find c);
    names_ok : ready pool Some (ExtendedVectorProgram.new_tuple v);
    functions_ok : InvocationProgram.supported (code c) pool
  }.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation optional := (accepted_ref hold).
  Local Notation borrowed := (RegisteredBorrow.reserved (Σ:=Σ) pool).
  Local Notation call item f := (answer γ pool η item f).

  Definition lookup (x : request Id * Id) := ExtendedProgram.find c (global_dict x.1.1).
  Definition services := Entries (call Some (start c)) (call no lookup)
    (ExtendedVectorProgram.services v vector_for γ pool η)
    (InvocationProgram.services (code c) pool packed γ η).
  Definition entry := ExtendedStages.entry services.

  Lemma realize : realizable entry.
  Proof.
    apply ExtendedStages.realize. split; first apply realize_answer.
    split; first apply realize_answer. split.
    - apply ExtendedVectorProgram.realize.
    - apply InvocationProgram.realize.
  Qed.

  Variable input : request Id -> iProp Σ.

  (* The interpreter can issue live labels several times, including
     the labels of temporary tuples and of the function being dropped.
     Only borrowed label evidence is available for builtins. *)
  Theorem implement : supported ->
    ⊢ loan_operation current input optional observed entry.
  Proof.
    intros Hsafe.
    iApply (ExtendedStages.implement (Runtime.ExtendedProgram.counted c)
      current input hold borrowed scalar scalar services).
    iSplit.
    - iApply (implement_reply γ pool η Some (start c) input).
      intros a s. apply (defaults_ok Hsafe).
    - iSplit.
      + iApply (RegisteredBorrow.implement γ pool η lookup (together input hold)).
        intros a s. apply (builtins_ok Hsafe).
      + iSplit.
        * iApply (ExtendedVectorProgram.implement v vector_for γ pool η
            (prepared input hold borrowed) (names_ok Hsafe)).
        * iApply (InvocationProgram.implement (code c) pool packed γ η
            (frame input hold borrowed scalar) (functions_ok Hsafe)).
  Qed.

  Local Notation account :=
    (track_evaluate (Runtime.ExtendedProgram.public c)
      (Runtime.ExtendedProgram.counted c) (linked c)).

  Lemma hidden : supported ->
    ⊢ loan_operation (private_roots γ pool η) input optional plain entry.
  Proof.
    intros Hsafe. iApply (RegisteredOutcome.hide γ pool η input id optional
      plain observed entry account). iApply (implement Hsafe).
  Qed.

  Theorem execute x s rs out t :
    supported -> ExtendedProgram.run c x s = (out,t) ->
    input x -∗ store s rs None ==∗
      input x ∗ RegisteredNullable.returned γ pool η rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iApply (RegisteredOutcome.execute γ pool η input id optional
      plain observed entry account x (ExtendedProgram.run c x) s rs out t
      realize (run_ok c x) Hrun with "[] Ha Hw").
    iApply (implement Hsafe).
  Qed.
End Program.
