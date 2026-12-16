From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text PathDecode ProductDrop ByteExecution.
From SnakeEyes.Iris Require Import Contract Argument Loan LoanProjection ResultLoan
  OperatorPhase LengthConversion ModuleMetadata PathDecode ProductDrop ExtendLoan ScopedCall
  Realization RealizeEffects.

Record entries (Σ : gFunctors) (O E : Type) := Entries {
  name_call : binding Σ text (api_result O E);
  path_calls : PathDecode.entries Σ O E;
  object_call : binding Σ (ModuleMetadata.request O) (api_result O E)
}.
Arguments Entries {Σ O E} _ _ _.
Arguments name_call {Σ O E} _.
Arguments path_calls {Σ O E} _.
Arguments object_call {Σ O E} _.

Section Ownership.
  Context {Σ : gFunctors} {O : Type}.
  Variable bytes : text -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation path := (accepted_ref bytes).

  Definition input := together (together (together bytes hold) path) path.
  Definition pair_owned := together hold (accepted_ref hold).
  Definition all_owned := together pair_owned (accepted_ref hold).
End Ownership.

Section Execution.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : text -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable b : entries Σ O E.
  Local Notation caller := (input bytes hold).
  Local Notation path := (accepted_ref bytes).
  Local Notation optref := (accepted_ref hold).
  Local Notation pairref := (pair_owned hold).
  Local Notation triple := (all_owned hold).
  Local Notation read := (name_call b).
  Local Notation fs := (path_calls b).
  Local Notation dec := (drop fs).
  Local Notation retire := (release (paths p)).
  Local Notation close := (both dec (opt dec)).
  Local Notation partial_arg := (λ a : ByteExecution.request O * O,cached a.1).

  Definition primitives :=
    (loan_operation runtime bytes hold (decode_name p) read ∗
     PathDecode.primitives (paths p) runtime hold bytes fs ∗
     loan_operation runtime (ModuleMetadata.input hold) hold (evaluate p) (object_call b))%I.
  Definition realized := realizable read ∧ PathDecode.realized fs ∧ realizable (object_call b).

  Definition start := ExtendLoan.entry pair (reindex_binding read raw)
    (reindex_binding (direct fs) partial_arg) dec.
  Definition acquire := ExtendLoan.entry pack start
    (reindex_binding (source_call fs) lookup_path) close.
  Definition entry := ScopedCall.entry acquire (reindex_binding (object_call b) args)
    (both close (opt dec)).

  Lemma start_ok :
    primitives -∗ loan_operation runtime caller pairref (partial p) start.
  Proof.
    iIntros "(#Hname & #Hpaths & _)". iPoseProof (direct_ok with "Hpaths") as "#Hdirect".
    iDestruct "Hpaths" as "(_ & _ & _ & _ & #Hdrop)".
    iApply (ExtendLoan.implement runtime caller hold optref pairref pair
      (reindex_binding read raw) (reindex_binding (direct fs) partial_arg) dec
      (λ a,decode_name p (raw a)) (λ a,decode (paths p) (partial_arg a))
      retire with "[] [] Hdrop").
    - by iIntros (n c) "$ $".
    - iApply (loan_project runtime caller bytes hold raw (decode_name p) read with "Hname").
      iIntros (a) "[[[$ Hcode] Hsrc] Hcp]". iIntros "$". by iFrame.
    - iApply (loan_project runtime (together caller hold) path optref partial_arg
        (decode (paths p)) (direct fs) with "Hdirect").
      iIntros (a) "[[Ha $] Hn]". iIntros "$". by iFrame.
  Qed.

  Lemma close_ok :
    primitives -∗ drop_value_spec runtime pairref (release_partial p) close.
  Proof.
    iIntros "(_ & (_ & _ & _ & _ & #Hdrop) & _)".
    iApply (drop_both with "Hdrop []"). by iApply (drop_optional with "Hdrop").
  Qed.

  Lemma acquire_ok :
    primitives -∗ loan_operation runtime caller triple (inputs p) acquire.
  Proof.
    iIntros "#H".
    iApply (ExtendLoan.implement runtime caller pairref optref triple pack start
      (reindex_binding (source_call fs) lookup_path) close (partial p)
      (λ a,source (paths p) (lookup_path a)) (release_partial p) with "[] [] []").
    - by iIntros (a src) "[$ $] $".
    - by iApply (start_ok with "H").
    - iApply (loan_project runtime (together caller pairref) (together path optref) optref
        lookup_path (source (paths p)) (source_call fs) with "[]").
      + iIntros (a) "[[[Ha $] Hcp] [Hn $]]". iIntros "[$ $]". by iFrame.
      + iDestruct "H" as "(_ & #Hpaths & _)". by iApply (source_ok with "Hpaths").
    - by iApply (close_ok with "H").
  Qed.

  (* The object call can change the world on both exits. Pass the
     returned world and indicator to each destructor, while preserving
     all input loans and any independently owned object result. *)
  Theorem implement : primitives -∗ loan_operation runtime caller hold (execute p) entry.
  Proof.
    iIntros "#H".
    iApply (ScopedCall.implement runtime caller triple hold acquire
      (reindex_binding (object_call b) args) (both close (opt dec)) (inputs p)
      (λ a d,evaluate p (args (a,d))) (release_inputs p) with "[] [] []").
    - by iApply (acquire_ok with "H").
    - iDestruct "H" as "(_ & _ & #Hobject)".
      iApply (loan_project runtime (together caller triple) (ModuleMetadata.input hold)
        hold args (evaluate p) (object_call b) with "Hobject").
      iIntros (a) "[[[[Hraw $] Hpath] Hcache] [[$ $] $]]".
      iIntros "[[[$ $] $] $]". by iFrame.
    - iApply (drop_both with "[] []"); first by iApply (close_ok with "H").
      iDestruct "H" as "(_ & (_ & _ & _ & _ & #Hdrop) & _)".
      by iApply (drop_optional with "Hdrop").
  Qed.

  Lemma realize : realized -> realizable entry.
  Proof.
    intros (Hn & Hpaths & Ho).
    have [Hd Hs] := conj (realize_direct fs Hpaths) (realize_source fs Hpaths).
    destruct Hpaths as (_ & _ & _ & _ & Hdrop).
    have Hopt := realize_opt dec Hdrop.
    have Hclose := realize_both _ _ Hdrop Hopt.
    apply ScopedCall.realize; [|by apply realize_reindex|by apply realize_both].
    apply ExtendLoan.realize; [|by apply realize_reindex|done].
    apply ExtendLoan.realize; [by apply realize_reindex|by apply realize_reindex|done].
  Qed.
End Execution.
