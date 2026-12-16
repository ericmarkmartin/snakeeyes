From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache CacheConfirmation.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan OperatorPhase
  Publication LengthConversion ScalarLoan ResultLoan CacheRetirement Realization RealizeEffects.

Section Confirmation.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation ops := (module_ops m).
  Local Notation result := (api_result (option O) E).
  Local Notation borrow := (together hold hold).
  Local Notation extra := (accepted_ref hold).
  Variable read : binding Σ O result.
  Variable init : binding Σ (O * O) (api_result unit E).
  Variable drop : binding Σ O unit.
  Variable prune : binding Σ E unit.
  Local Notation read_spec := (loan_operation runtime hold extra (find m) read).
  Local Notation init_spec :=
    (loan_operation runtime borrow scalar (λ a, ensure_initialized m a.1 a.2) init).
  Local Notation drop_spec := (drop_value_spec runtime hold (release_value ops) drop).

  Definition revalidate := dependent_binding (λ a : O * O,
    chain_binding init (reindex_binding read (λ _,a.1))).

  Definition confirm_read := dependent_binding (λ a : O * O,
    publish_binding revalidate (finish_read m drop prune a.2)).

  (* A first miss and a cached Python None both bypass initialization.
     The latter transfers a real strong reference to the caller. *)
  Definition continue := dependent_binding (λ a : O * option O,
    match a.2 with
    | None => pure_binding (λ _,None)
    | Some x => if same m x (none_value ops)
                then pure_binding (λ _,Some x)
                else reindex_binding confirm_read (λ _,(a.1,x))
    end).
  Definition get_entry := result_entry read continue.

  Lemma implement_revalidate :
    read_spec -∗ init_spec -∗
    loan_operation runtime borrow extra (λ a, read_again m a.1 a.2) revalidate.
  Proof.
    iIntros "#Hread #Hinit !>" ([name old] w) "Hpair Hw".
    iApply (run_chain runtime init (reindex_binding read (λ _ : unit,name)) (name,old)
      (ensure_initialized m name old) (λ _, find m name) w _ _ with "(Hinit Hpair Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros ([] mid _) "[[Hname Hold] _] Hw".
      iApply (run_effect_wand runtime read name _ _ _ _ with "(Hread Hname Hw)").
      iIntros (out after _) "[Hname Hout]". by iFrame.
  Qed.

  Lemma implement_confirm :
    read_spec -∗ init_spec -∗ drop_spec -∗ trim_spec m runtime prune -∗
    result_service runtime hold hold extra (confirm m) confirm_read.
  Proof.
    iIntros "#Hread #Hinit #Hdrop #Htrim".
    iPoseProof (implement_revalidate with "Hread Hinit") as "#Hcheck".
    iIntros "!>" (name old w) "Hname Hold Hw".
    iPoseProof ("Hcheck" $! (name,old) w with "[Hname Hold] Hw") as "H"; first by iFrame.
    iApply (run_wand revalidate with "H"). iIntros (seen) "H".
    iDestruct "H" as (mid Hread) "[[[Hname Hold] Hseen] Hw]".
    iPoseProof (run_finish m runtime hold drop prune old seen mid
      with "Hdrop Htrim Hold Hseen Hw") as "H".
    iApply (run_wand (finish_read m drop prune old) with "H").
    iIntros (out) "H". iDestruct "H" as (after Hfinish) "[Hout Hw]".
    iExists after. iFrame. iPureIntro. apply finish_exact. by exists seen,mid.
  Qed.

  Theorem implement_get :
    read_spec -∗ init_spec -∗ drop_spec -∗ trim_spec m runtime prune -∗
    loan_operation runtime hold extra (get_module m) get_entry.
  Proof.
    iIntros "#Hread #Hinit #Hdrop #Htrim".
    iPoseProof (implement_confirm with "Hread Hinit Hdrop Htrim") as "#Hconfirm".
    iApply (implement_result with "Hread").
    iIntros "!>" (name [old|] w) "Hname Hold Hw".
    - rewrite /continue /dependent_binding /=.
      destruct (same m old (none_value ops)).
      + iExists w. by iFrame.
      + by iApply ("Hconfirm" $! name old w with "Hname Hold Hw").
    - iExists w. by iFrame.
  Qed.

  Lemma realize_get :
    realizable read -> realizable init -> realizable drop -> realizable prune ->
    realizable get_entry.
  Proof.
    intros Hread Hinit Hdrop Hprune.
    have Hagain : realizable revalidate.
    { intros [name old] Φ. exact (realize_chain _ _ Hinit
        (realize_reindex _ (λ _ : unit,name) Hread) (name,old) Φ). }
    have Hconfirm : realizable confirm_read.
    { intros [name old] Φ. exact (realize_publication _ _ Hagain
        (realize_finish m drop prune old Hdrop Hprune) (name,old) Φ). }
    apply realize_result; first done. intros [name [old|]] Φ.
    - rewrite /continue /dependent_binding /=. destruct (same m old (none_value ops)).
      + iIntros "H". by iExists (Returned (Some old)).
      + exact (Hconfirm (name,old) Φ).
    - iIntros "H". by iExists (Returned None).
  Qed.
End Confirmation.
