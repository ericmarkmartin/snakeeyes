From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ScopedCall DiscardThen ModuleMetadata.
From SnakeEyes.Iris Require Import Contract Argument Loan LoanProjection WorldLoan ResultLoan
  LengthConversion OperatorPhase ScalarLoan ScopedCall DiscardThen Realization RealizeEffects.

Record entries (Σ : gFunctors) (O E : Type) := Entries {
  dictionary : binding Σ O (api_result O E);
  arguments : binding Σ (request O * O) (fields O);
  bootstrap : binding Σ unit (api_result O E);
  call_fixup : binding Σ (fields O * O) (api_result O E);
  run_code : binding Σ (ModuleEvaluation.parameters O) (api_result O E);
  drop : binding Σ O unit
}.
Arguments Entries {Σ O E} _ _ _ _ _ _.
Arguments dictionary {Σ O E} _.
Arguments arguments {Σ O E} _.
Arguments bootstrap {Σ O E} _.
Arguments call_fixup {Σ O E} _.
Arguments run_code {Σ O E} _.
Arguments drop {Σ O E} _.

Section Ownership.
  Context {Σ : gFunctors} {O : Type}.
  Variable hold path : O -> iProp Σ.
  Local Notation optional := (accepted_ref hold).

  Definition input := together (together (together hold hold) optional) optional.
  Definition metadata := together (together (together hold hold) path) optional.
  Definition frame_args := together hold (together hold hold).
End Ownership.

Section Execution.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold path : O -> iProp Σ.
  Variable b : entries Σ O E.
  Local Notation caller := (input hold).
  Local Notation selected := (metadata hold path).
  Local Notation held := (together caller hold).
  Local Notation ask := (λ _ : fields O,tt).
  Local Notation use := (arguments b).
  Local Notation dec := (drop b).

  Definition primitives :=
    (loan_operation runtime hold hold (prepare p) (dictionary b) ∗
     selection runtime held selected (select p) use ∗
     loan_operation runtime scalar hold (λ _ : unit,external p) (bootstrap b) ∗
     loan_operation runtime (together selected hold) hold (fixup p) (call_fixup b) ∗
     loan_operation runtime (frame_args hold) hold (evaluate p) (run_code b) ∗
     drop_value_spec runtime hold (release p) dec)%I.
  Definition realized :=
    realizable (dictionary b) ∧ realizable use ∧ realizable (bootstrap b) ∧
    realizable (call_fixup b) ∧ realizable (run_code b) ∧ realizable dec.

  Definition invoke_entry := ScopedCall.entry (reindex_binding (bootstrap b) ask) (call_fixup b) dec.
  Definition metadata_entry := loan_binding use invoke_entry.
  Definition worker := DiscardThen.entry frame metadata_entry dec (run_code b).
  Definition entry := ScopedCall.entry (reindex_binding (dictionary b) name) worker dec.

  (* Two nested temporary owners, one module dictionary and one
     external module. The result of fixup is itself another owner.
     Its finalizer completes before code execution starts. *)
  Theorem implement :
    primitives -∗ loan_operation runtime caller hold (execute p) entry.
  Proof.
    iIntros "(#Hdict & #Hargs & #Hget & #Hfix & #Hcode & #Hdrop)".
    iApply (ScopedCall.implement runtime caller hold hold (reindex_binding (dictionary b) name)
      worker dec (λ a,prepare p (name a)) (λ a d,perform p (a,d)) (release p)
      with "[] [] Hdrop").
    - iApply (loan_project runtime caller hold hold name (prepare p) (dictionary b)
        with "Hdict").
      iIntros (a) "[[[$ Hcode] Hpath] Hcached]". iIntros "$". by iFrame.
    - iApply (DiscardThen.implement runtime held (frame_args hold) hold hold
        frame metadata_entry dec (run_code b) (configure p) (release p) (evaluate p)
        with "[] Hdrop Hcode").
      + iIntros (a) "[[[[Hn Hco] Hpath] Hcache] Hd]".
        iSplitL "Hn Hco Hd"; first by iFrame.
        iIntros "[Hn [Hco Hd]]". by iFrame.
      + iApply (WorldLoan.implement runtime held selected hold (select p) use invoke_entry
          (invoke p) with "Hargs []").
        iApply (ScopedCall.implement runtime selected hold hold
          (reindex_binding (bootstrap b) ask) (call_fixup b) dec
          (λ _,external p) (λ a x,fixup p (a,x)) (release p) with "[] [] Hdrop").
        2: { iIntros "!>" ([args x] w) "Ha Hw". by iApply ("Hfix" with "Ha Hw"). }
        iApply (loan_project runtime selected scalar hold ask (λ _,external p)
          (bootstrap b) with "Hget").
        iIntros (a) "Ha". iSplit; first done. by iIntros "_".
  Qed.

  Lemma realize : realized -> realizable entry.
  Proof.
    intros (Hdict & Hargs & Hget & Hfix & Hcode & Hdrop).
    apply ScopedCall.realize; [by apply realize_reindex| |done].
    apply DiscardThen.realize; [|done|done].
    apply realize_loan; first done.
    apply ScopedCall.realize; [by apply realize_reindex|done|done].
  Qed.
End Execution.
