From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects VectorArguments
  ExtendedVector ExtendedVectorLedger ExtendedVectorProgram.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Loan ResultLoan
  ScalarLoan RegisteredReply RegisteredDrop ObservedRun Realization ExtendedVector.

Section Program.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S Id.
  Variable args : A -> vector_args Id.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation no := (λ _,None).
  Local Notation call item f := (answer γ pool η item f).
  Local Notation names := (Runtime.ExtendedVectorProgram.new_tuple c).
  Local Notation release := (Runtime.ExtendedVectorProgram.drop c).
  Local Notation free := (Runtime.ExtendedVectorProgram.deallocate c).
  Local Notation p := (Runtime.ExtendedVectorProgram.public c).
  Local Notation q := (Runtime.ExtendedVectorProgram.counted c).

  Definition allocate a := names (length (vector_keys (args a))).
  Definition install (a : A * Id) := arrange c (args a.1) a.2.

  (* This model records reserve/fill/free effects in S. The temporary
     buffer has no representation as a Python object or as native bytes. *)
  Definition services := Entries (call Some allocate) (call no install)
    (RegisteredDrop.entry γ pool η Some release)
    (RegisteredDrop.entry γ pool η no (λ n _,free n)).

  Lemma realize : realized services.
  Proof.
    repeat apply conj; first [apply realize_answer|apply RegisteredDrop.realize].
  Qed.

  Variable input : A -> iProp Σ.

  Lemma place_ok : ⊢ loan_operation current (together input hold)
    (accepted_ref scalar) (λ a,place q (args a.1) a.2) (ExtendedVector.install services).
  Proof.
    iApply (ObservedRun.implement no (λ a : A * Id,place p (args a.1) a.2)
      (λ a,place q (args a.1) a.2) install
      (λ a,buffers p q (linked c) (args a.1) a.2)
      (λ a,arrange_ok c (args a.1) a.2)
      γ pool η (together input hold) (accepted_ref scalar)).
    - intros a s. unfold install,arrange. by destruct (Runtime.ExtendedVectorProgram.allocate c
        (length (vector_values (args a.1))) s) as [[|] u].
    - by iIntros ([n|]) "_".
  Qed.

  Theorem implement : ready pool Some names ->
    ⊢ primitives q args current input hold scalar services.
  Proof.
    intros Hready. iSplit.
    - iApply (implement_reply γ pool η Some allocate input). intros a s. apply Hready.
    - iSplit; first iApply place_ok. iSplit.
      + iApply (RegisteredDrop.implement γ pool η Some release).
      + iApply (RegisteredDrop.implement γ pool η no (λ n _,free n)).
  Qed.
End Program.
