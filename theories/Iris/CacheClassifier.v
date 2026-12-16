From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache CacheStatus.
From SnakeEyes.Iris Require Import Contract LengthConversion CacheAssembly OptionalLogical
  Realization.

Section Classifier.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable ops : operations Σ O E.
  Local Notation release := (release_value (module_ops m)).
  Local Notation drop := (release_ref _ _ _ ops).
  Local Notation worker := (lookup m runtime ops).

  Definition classify_open (outer : W -> option E -> iProp Σ) := checked outer drop worker.
  Definition open_result (outer : W -> option E -> iProp Σ) x w z :=
    (hold x ∗ ∃ out after, ⌜status_trace m x w out after⌝ ∗
      ⌜z = (encode_result (λ b : bool, if b then 1%Z else 0%Z) (-1)%Z out).1⌝ ∗
      outer after (pending out))%I.
  Definition classify := classify_open runtime.
  Definition classified := open_result runtime.

  (* Use one release service for every temporary and for the caller's
     final disposition of the returned reference. No aggregate lookup
     contract is assumed here. *)
  Theorem run_open outer x w :
    open_primitives m runtime hold ops outer -∗ hold x -∗ outer w None -∗
    run (classify_open outer) x (open_result outer x w).
  Proof.
    iIntros "#Hsvc Hx Hw".
    iPoseProof (implement_open m runtime hold ops outer with "Hsvc") as "#Hget".
    iDestruct "Hsvc" as "(_ & _ & _ & _ & _ & _ & _ & #Hdrop & _)".
    iPoseProof (run_checked_entry outer hold hold release drop (get_module m) worker x w
      with "Hget Hdrop Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (z) "[[_ $] H]".
    iDestruct "H" as (out after Hrun) "[Hz Hw]". iExists out,after. iFrame.
    iPureIntro. by apply status_exact.
  Qed.

  Theorem run_classify x w :
    primitives m runtime hold ops -∗ hold x -∗ runtime w None -∗
    run classify x (classified x w).
  Proof. exact (run_open runtime x w). Qed.

  Lemma realize_open outer : realizable_operations ops -> realizable (classify_open outer).
  Proof.
    intros H. apply (realize_checked_entry outer drop worker);
      first exact (realize_lookup m runtime ops H).
    destruct H as (_ & _ & _ & _ & _ & _ & _ & Hdrop & _). done.
  Qed.

  Lemma realize_classify : realizable_operations ops -> realizable classify.
  Proof. exact (realize_open runtime). Qed.

  (* Partial-correctness bindings do not by themselves guarantee a
     witness. With realizability for each service the composed run
     yields the trace and the actual post-call resources. *)
  Theorem execute_open outer x w :
    realizable_operations ops ->
    open_primitives m runtime hold ops outer -∗ hold x -∗ outer w None ==∗
      ∃ z, open_result outer x w z.
  Proof.
    iIntros (H) "Hsvc Hx Hw". iPoseProof (run_open outer x w with "Hsvc Hx Hw") as "Hr".
    by iApply (realize_open outer H).
  Qed.

  Theorem execute_classify x w :
    realizable_operations ops ->
    primitives m runtime hold ops -∗ hold x -∗ runtime w None ==∗
      ∃ z, classified x w z.
  Proof. exact (execute_open runtime x w). Qed.
End Classifier.
