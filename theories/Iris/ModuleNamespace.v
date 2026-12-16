From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnFailure ModuleNamespace.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods OperatorPhase
  LengthConversion ResultLoan Loan ScalarLoan LoanProjection OnFailure StatusThen Realization RealizeEffects.

Record entries (Σ : gFunctors) (O E : Type) := Entries {
  add : binding Σ O (api_result O E);
  dictionary : binding Σ O O;
  contains : binding Σ O (api_result bool E);
  write : binding Σ O (api_result unit E);
  copy : binding Σ O (api_result O E);
  handle_failure : binding Σ (O * E) E;
  drop : binding Σ O unit
}.
Arguments Entries {Σ O E} _ _ _ _ _ _ _.
Arguments add {Σ O E} _.
Arguments dictionary {Σ O E} _.
Arguments contains {Σ O E} _.
Arguments write {Σ O E} _.
Arguments copy {Σ O E} _.
Arguments handle_failure {Σ O E} _.
Arguments drop {Σ O E} _.

Section Dictionary.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold loan : O -> iProp Σ.
  Variable b : entries Σ O E.
  Local Notation both := (together hold loan).
  Local Notation key := (@fst O O).
  Local Notation arg := (@snd O O).
  Local Notation get := (dictionary b).
  Local Notation handle := (handle_failure b).
  Local Notation dec := (drop b).

  (* Access to the dictionary is a temporary loan backed by the held
     module, and does not itself produce a reference for the caller. *)
  Definition field_spec :=
    (□ ∀ obj d w, ⌜field p w obj = Some d⌝ -∗ hold obj -∗ runtime w None -∗
      run get obj (λ x,⌜x = d⌝ ∗ loan d ∗ (loan d -∗ hold obj) ∗ runtime w None))%I.

  Definition primitives :=
    (loan_operation runtime hold hold (acquire p) (add b) ∗
     field_spec ∗
     loan_operation runtime loan scalar (has_builtins p) (contains b) ∗
     loan_operation runtime loan scalar (install p) (write b) ∗
     loan_operation runtime loan hold (retain p) (copy b) ∗
     handler_spec runtime hold (remove p) handle ∗
     drop_value_spec runtime hold (release p) dec)%I.
  Definition realized :=
    realizable (add b) ∧ realizable get ∧ realizable (contains b) ∧
    realizable (write b) ∧ realizable (copy b) ∧ realizable handle ∧ realizable dec.

  Definition if_missing := dependent_binding (λ a : O * bool,
    if a.2 then pure_binding (λ _,tt) else reindex_binding (write b) fst).
  Definition check := result_entry (contains b) if_missing.
  Definition prepared := StatusThen.entry check (copy b).
  Definition protected_call := protected (focus key handle) (reindex_binding prepared arg).
  Definition use := dependent_binding (λ a : O * O,
    reindex_binding (cleanup_binding
      (loan_binding get (reindex_binding protected_call (pair a.1))) dec) arg).
  Definition entry := result_entry (add b) use.

  Lemma implement_check :
    loan_operation runtime loan scalar (has_builtins p) (contains b) -∗
    loan_operation runtime loan scalar (install p) (write b) -∗
    loan_operation runtime loan scalar (ensure p) check.
  Proof.
    iIntros "#Htest #Hwrite".
    iApply (implement_result runtime loan scalar scalar (contains b) if_missing
      (has_builtins p) (λ d flag w,if flag then succeed tt w else install p d w)
      with "Htest []").
    iIntros "!>" (d [|] w) "Hd _ Hw".
    - iExists w. by iFrame.
    - by iApply ("Hwrite" with "Hd Hw").
  Qed.

  Lemma implement_protected :
    loan_operation runtime loan scalar (ensure p) check -∗
    loan_operation runtime loan hold (retain p) (copy b) -∗
    handler_spec runtime hold (remove p) handle -∗
    loan_operation runtime both hold (λ a,guarded p a.1 a.2) protected_call.
  Proof.
    iIntros "#Hcheck #Hcopy #Hhandle".
    iApply (implement_failure runtime both hold (λ a,remove p (key a)) (focus key handle)
      (λ a,prepare p (arg a)) (reindex_binding prepared arg)).
    - iApply (loan_project runtime both loan hold arg (prepare p) prepared).
      + iIntros (a) "[Hname $]". iIntros "$". by iFrame.
      + by iApply (StatusThen.implement runtime loan hold check (copy b) (ensure p)
          (retain p) with "Hcheck Hcopy").
    - iApply (loan_handler runtime both hold key (remove p) handle with "Hhandle").
      iIntros (a) "[$ Hd]". iIntros "$". by iFrame.
  Qed.

  Theorem implement :
    readable p -> primitives -∗ loan_operation runtime hold hold (namespace p) entry.
  Proof.
    intros Hread.
    iIntros "(#Hadd & #Hfield & #Htest & #Hwrite & #Hcopy & #Hhandle & #Hdrop)".
    iPoseProof (implement_check with "Htest Hwrite") as "#Hcheck".
    iPoseProof (implement_protected with "Hcheck Hcopy Hhandle") as "#Hguard".
    iIntros "!>" (name s) "Hname Hw".
    iApply (run_chain runtime (add b) (reindex_binding use (pair name))
      name (acquire p name) (obtain p name) s _ _ with "(Hadd Hname Hw)").
    - by iIntros (e u _) "[$ _]".
    - iIntros (obj u Hadded) "[Hname Hobj] Hw".
      destruct (Hread name obj s u Hadded) as [d Hd].
      iApply (run_wand get with "(Hfield [//] Hobj Hw)").
      iIntros (x) "(-> & Hd & Hback & Hw)".
      iPoseProof ("Hguard" $! (name,d) u with "[Hname Hd] Hw") as "H"; first by iFrame.
      iApply (run_wand protected_call with "H"). iIntros (out) "H".
      iDestruct "H" as (v Hsetup) "[[[Hname Hd] Hresult] Hw]".
      iPoseProof ("Hback" with "Hd") as "Hobj".
      iApply (run_wand dec with "(Hdrop Hobj Hw)"). iIntros (_) "H".
      iDestruct "H" as (t Hrelease) "Hw". iExists t. iFrame. iPureIntro.
      exists d. split; first done. by exists v.
  Qed.

  Lemma realize : realized -> realizable entry.
  Proof.
    intros (Hadd & Hget & Htest & Hwrite & Hcopy & Hhandle & Hdrop).
    have Hcheck : realizable check.
    { apply realize_result; first done. intros [d [|]] Φ; last exact (Hwrite d Φ).
      iIntros "H". iModIntro. by iExists (Returned tt). }
    have Hguard : realizable protected_call.
    { apply realize_failure; last by apply realize_reindex.
      apply realize_reindex. by apply StatusThen.realize. }
    apply realize_result; first done. intros [name obj] Φ.
    exact (realize_cleanup _ _ (realize_loan _ _ Hget
      (realize_reindex _ (pair name) Hguard)) Hdrop obj Φ).
  Qed.
End Dictionary.
