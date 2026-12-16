From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Modules ImportCache
  RelativeNames ImportLevel DirectImport CacheStatus CacheConfirmation.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan OperatorPhase
  ScalarLoan ResultLoan CacheConfirm CacheRetirement SuccessLoan OnError LengthConversion
  Realization RealizeEffects.

Section Review.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation reg := (registry (resolution m)).
  Local Notation release := (release_value (module_ops reg)).
  Local Notation both := (together hold hold).
  Local Notation maybe := (accepted_ref hold).
  Variable read : binding Σ O (api_result (option O) E).
  Variable init : binding Σ (O * O) (api_result unit E).
  Variable drop : binding Σ O unit.
  Variable trim : binding Σ E unit.
  Local Notation checked := (on_error_binding (revalidate read init) (pair_drop drop)).
  Local Notation guard a := (on_error (drop_pair release) a (read_again reg a.1 a.2)).

  (* On error both the absolute name and the first hit must be
     released. The outer import call will then trim import frames.
     Only successful rechecks use the ordinary cache retirement rule. *)
  Definition retire := dependent_binding (λ a : (O * O) * option O,
    reindex_binding (finish_read reg drop trim a.1.2) (λ _,Returned a.2)).

  Definition review_entry := result_entry checked retire.

  Theorem implement_review :
    loan_operation runtime hold maybe (find reg) read -∗
    loan_operation runtime both scalar (λ a, ensure_initialized reg a.1 a.2) init -∗
    drop_value_spec runtime hold release drop -∗ trim_spec reg runtime trim -∗
    success_loan runtime both (λ a hit, hold a.1 ∗ maybe hit)%I
      (λ a, review m a.1 a.2) review_entry.
  Proof.
    iIntros "#Hread #Hinit #Hdrop #Htrim".
    iApply (chain_success runtime both (λ a hit, both a ∗ maybe hit)%I
      (λ a, guard a) (λ a, recheck reg a.2) _ checked retire).
    - iApply (guard_loan runtime both (drop_pair release) (pair_drop drop) maybe
        (λ a, read_again reg a.1 a.2) (revalidate read init) with "[] []").
      + by iApply (implement_revalidate reg runtime hold read init with "Hread Hinit").
      + by iApply (implement_pair_drop with "Hdrop").
    - iIntros "!>" ([[key old] hit] w) "[[Hkey Hold] Hhit] Hw".
      iPoseProof (run_finish reg runtime hold drop trim old (Returned hit) w
        with "Hdrop Htrim Hold Hhit Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hretire) "[Hout Hw]".
      have Hstep := proj2 (recheck_exact reg old hit w out after) Hretire.
      iExists after. iSplit; first done. destruct out as [x|e].
      + by iFrame.
      + by exfalso; apply (recheck_no_error _ _ _ _ _ _ Hstep).
  Qed.

  Lemma realize_review :
    realizable read -> realizable init -> realizable drop -> realizable trim ->
    realizable review_entry.
  Proof.
    intros Hr Hi Hd Ht. apply realize_result.
    - apply realize_on_error; last by apply realize_pair_drop.
      intros [key old] Φ. exact (realize_chain _ _ Hi
        (realize_reindex _ (λ _ : unit,key) Hr) (key,old) Φ).
    - intros [[key old] hit] Φ. exact (realize_finish reg drop trim old Hd Ht (Returned hit) Φ).
  Qed.
End Review.
