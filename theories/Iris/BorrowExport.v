From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Reference Observation OptionalObject Loan
  ScalarLoan Publication Realization RealizeEffects.

Section Borrow.
  Context {Σ : gFunctors} {W O E H V X A : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> X -> iProp Σ.
  Variable loan : X -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable address : W -> O -> H.
  Local Notation result := (api_result O E).

  Definition valid (w : W) (r : result) :=
    match r with Returned x => live w x | Raised _ => True end.

  (* A borrowed publication consumes no result root. A successful
     operation must justify liveness after all temporary releases,
     and the representation is computed in that same state. *)
  Definition borrow_publisher (publish : binding Σ result V) :=
    (□ ∀ w r, ⌜valid w r⌝ -∗ runtime w (pending r) -∗
      run publish r (λ v, ⌜current_borrow denotes live address w
        (encode_result (@Some O) None r).1 v⌝ ∗ runtime w (pending r)))%I.

  Variable action : X -> effect W O E.
  Variable resolve : binding Σ A X.
  Variable entry : binding Σ X result.
  Variable publish : binding Σ result V.
  Definition borrowed_entry := loan_binding resolve (publish_binding entry publish).

  Lemma realize_borrowed :
    realizable resolve -> realizable entry -> realizable publish -> realizable borrowed_entry.
  Proof. intros Hr He Hp. apply realize_loan; first done. by apply realize_publication. Qed.

  Theorem publish_borrow :
    (∀ x w obj after, action x w (Returned obj) after -> live after obj) ->
    loan_spec runtime input loan resolve -∗
    loan_operation runtime loan scalar action entry -∗
    borrow_publisher publish -∗
    borrowed_spec runtime input denotes action live address borrowed_entry.
  Proof.
    intros Hlive. iIntros "#Hloan #Hentry #Hpub !>" (p x w _) "Hp Hw".
    iApply (run_wand resolve with "(Hloan Hp Hw)"). iIntros (y) "(-> & Hx & Hclose & Hw)".
    iApply (run_wand entry with "(Hentry Hx Hw)"). iIntros (r) "H".
    iDestruct "H" as (after Hrun) "[[Hx _] Hw]".
    iPoseProof ("Hpub" $! after r with "[] Hw") as "H".
    { iPureIntro. destruct r as [obj|e]; last done. exact (Hlive _ _ _ _ Hrun). }
    iApply (run_wand publish with "H"). iIntros (v) "[Hv Hw]".
    iSplitL "Hx Hclose"; first by iApply "Hclose". iExists r,after. by iFrame.
  Qed.
End Borrow.

Lemma logical_borrower {Σ : gFunctors} {W O E}
    (runtime : W -> option E -> iProp Σ) (live : W -> O -> Prop) :
  ⊢ borrow_publisher runtime live (@eq (option O)) (λ _ x,x) publish_logical.
Proof. iIntros "!>" (w [x|e] Hv) "Hw"; by iFrame. Qed.
