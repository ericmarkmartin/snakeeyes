From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text CompilerStages.
From SnakeEyes.Iris Require Import Contract Loan LoanProjection Argument ResultLoan
  ScalarLoan ScalarResult LengthConversion ScopedCall Realization RealizeEffects.

Definition opened O := (source O * unit)%type.
Record entries (Σ : gFunctors) (O E T : Type) := Entries {
  decode : binding Σ text (api_result O E);
  drop : binding Σ O unit;
  allocate : binding Σ unit (api_result unit E);
  free : binding Σ unit unit;
  audit : binding Σ (opened O) (api_result unit E);
  parse : binding Σ (opened O) (api_result T E);
  emit : binding Σ (opened O * T) (api_result O E)
}.
Arguments Entries {Σ O E T} _ _ _ _ _ _ _.
Arguments decode {Σ O E T} _.
Arguments drop {Σ O E T} _.
Arguments allocate {Σ O E T} _.
Arguments free {Σ O E T} _.
Arguments audit {Σ O E T} _.
Arguments parse {Σ O E T} _.
Arguments emit {Σ O E T} _.

Definition select {O} (a : inputs * O) : source O := (a.1.1,a.2).

Section Compilation.
  Context {Σ : gFunctors} {W O E T : Type}.
  Variable p : profile W O E T.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : text -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable ticket : unit -> iProp Σ.
  Variable tree : T -> iProp Σ.
  Variable b : entries Σ O E T.
  Local Notation pair := (together bytes bytes).
  Local Notation file := (together bytes hold).
  Local Notation active := (together file ticket).
  Local Notation start := (λ _ : source O,tt).
  Local Notation alloc := (reindex_binding (allocate b) start).
  Local Notation request := (λ a : opened O,notify p a.1).
  Local Notation read := (λ a : opened O,read_tree p a.1).
  Local Notation build := (λ a : opened O,write_code p a.1).

  (* The arena token is lent through every stage. Parsing can produce
     a linear resource tied to its syntax tree. The generator consumes
     this resource, returning the arena loan even on an exception. *)
  Definition primitives :=
    (loan_operation runtime bytes hold (filename p) (decode b) ∗
     drop_value_spec runtime hold (retire p) (drop b) ∗
     loan_operation runtime scalar ticket (λ _,open_arena p) (allocate b) ∗
     drop_value_spec runtime ticket (close_arena p) (free b) ∗
     loan_operation runtime active scalar request (audit b) ∗
     loan_operation runtime active tree read (parse b) ∗
     result_service runtime active tree hold build (emit b))%I.
  Definition realized :=
    realizable (decode b) ∧ realizable (drop b) ∧ realizable (allocate b) ∧
    realizable (free b) ∧ realizable (audit b) ∧ realizable (parse b) ∧ realizable (emit b).

  Definition body := then_call (audit b) (result_entry (parse b) (emit b)).
  Definition worker := ScopedCall.entry alloc body (free b).
  Definition entry := ScopedCall.entry (reindex_binding (decode b) snd)
    (reindex_binding worker select) (drop b).

  Lemma body_ok : primitives -∗
    loan_operation runtime active hold (λ a,generate p a.1) body.
  Proof.
    iIntros "(_ & _ & _ & _ & #Haudit & #Hparse & #Hemit)".
    iApply (ScalarResult.sequence runtime active hold (audit b)
      (result_entry (parse b) (emit b)) request (λ a,chain (read a) (build a))
      with "Haudit []").
    by iApply (implement_result runtime active tree hold (parse b) (emit b)
      read build with "Hparse Hemit").
  Qed.

  Lemma worker_ok : primitives -∗ loan_operation runtime file hold (inside p) worker.
  Proof.
    iIntros "#H". iPoseProof (body_ok with "H") as "#Hbody".
    iDestruct "H" as "(_ & _ & #Halloc & #Hfree & _)".
    iApply (ScopedCall.implement runtime file ticket hold alloc body (free b)
      (λ _,open_arena p) (λ a _,generate p a) (close_arena p) with "[] Hbody Hfree").
    iApply (loan_project runtime file scalar ticket start (λ _,open_arena p)
      (allocate b) with "Halloc").
    iIntros (a) "Ha". iSplit; first done. by iIntros "_".
  Qed.

  Theorem implement : primitives -∗ loan_operation runtime pair hold (compile p) entry.
  Proof.
    iIntros "#H". iPoseProof (worker_ok with "H") as "#Hworker".
    iDestruct "H" as "(#Hfile & #Hdrop & _)".
    iApply (ScopedCall.implement runtime pair hold hold (reindex_binding (decode b) snd)
      (reindex_binding worker select) (drop b) (λ a,filename p a.2)
      (λ a path,inside p (a.1,path)) (retire p) with "[] [] Hdrop").
    - iApply (loan_project runtime pair bytes hold snd (filename p) (decode b) with "Hfile").
      iIntros (a) "[Ha $]". iIntros "$". by iFrame.
    - iApply (loan_project runtime (together pair hold) file hold select (inside p) worker
        with "Hworker"). iIntros (a) "[[$ Hname] $]". iIntros "[$ $]". by iFrame.
  Qed.

  Lemma realize : realized -> realizable entry.
  Proof.
    intros (Hd & Hr & Ho & Hf & Ha & Hp & He).
    apply ScopedCall.realize; [by apply realize_reindex|apply realize_reindex|done].
    apply ScopedCall.realize; [by apply realize_reindex| |done].
    apply realize_then; first done. by apply realize_result.
  Qed.
End Compilation.
