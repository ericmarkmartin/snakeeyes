From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects EvalInvocation InvocationProgram.
From SnakeEyes.Iris Require Import Contract Ownership Loan ResultLoan ScalarLoan
  Relinquish RegisteredReply Realization EvalInvocation.

Section Program.
  Context {S A X : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Local Notation no := (λ _,None).

  Record supported := {
    function_ok : ready pool Some (construct c);
    activation_ok : ready pool no (prepare c);
    result_ok : ready pool Some (resume c)
  }.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable req : X -> request Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation answer item f := (RegisteredReply.answer γ pool η item f).

  Definition build x := construct c (constructor (req x)).
  Definition enter (a : X * Id) := prepare c (setup_for (req a.1) a.2).
  Definition services := Entries (answer Some build) (answer no enter)
    (answer Some (resume c)).

  Lemma realize : realized services.
  Proof. repeat apply conj; apply realize_answer. Qed.

  Variable input : X -> iProp Σ.

  Theorem implement : supported ->
    ⊢ primitives (counted c) req current input hold scalar services.
  Proof.
    intros Hsafe. iSplit.
    - iApply (implement_reply γ pool η Some build input). intros x s. apply (function_ok Hsafe).
    - iSplit.
      + iApply (implement_reply γ pool η no enter (together input hold)).
        intros a s. apply (activation_ok Hsafe).
      + iApply (consume_loan current scalar hold).
        iApply (implement_reply γ pool η Some (resume c) scalar (result_ok Hsafe)).
  Qed.
End Program.
