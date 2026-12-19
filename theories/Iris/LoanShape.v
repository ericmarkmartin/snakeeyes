From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Loan LoanList Realization.

Section Lists.
  Context {Σ : gFunctors} {W H X E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> X -> iProp Σ.
  Variable borrow : X -> iProp Σ.
  Variable read : binding Σ H X.

  (* Handles may be chosen independently for every occurrence, even
     when several of them resolve to the same object. Return each
     permission to the slot from which it was borrowed. *)
  Definition inputs hs xs := ([∗ list] h;x ∈ hs;xs, receive h x)%I.

  Theorem loan_each :
    loan_spec runtime receive borrow read -∗
    loan_spec runtime inputs (list_borrowed borrow) (list_binding read).
  Proof.
    iIntros "#Hread !>" (hs xs w) "Ha Hw".
    iInduction hs as [|p hs] "IH" forall (xs).
    - iDestruct (big_sepL2_nil_inv_l with "Ha") as %->. iFrame.
      rewrite /inputs /list_borrowed big_sepL2_nil big_sepL_nil. by iFrame.
    - iDestruct (big_sepL2_cons_inv_l with "Ha") as (x tail ->) "[Hp Htail]".
      iApply (run_wand read with "(Hread Hp Hw)"). iIntros (y) "(-> & Hx & Hclose & Hw)".
      iPoseProof ("IH" $! tail with "Htail Hw") as "H".
      iApply (run_wand (list_binding read) with "H"). iIntros (ys) "(-> & Hxs & Hback & Hw)".
      rewrite /list_borrowed big_sepL_cons. iFrame. iSplit; first done.
      iIntros "[Hx Hxs]". rewrite /inputs big_sepL2_cons.
      iSplitL "Hx Hclose"; [by iApply "Hclose"|by iApply "Hback"].
  Qed.
End Lists.

Section Shape.
  Context {Σ : gFunctors} {W E H X A B : Type}.
  Variable prepare : H -> A.
  Variable unpack : B -> option X.
  Variable read : binding Σ A B.

  Definition decode : binding Σ H X.
  Proof.
    refine {| run := λ h Φ,run read (prepare h) (λ b,
      match unpack b with Some x => Φ x | None => False%I end) |}.
    iIntros (h Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (b) "H".
    destruct (unpack b) as [x|]; [by iApply "Hk"|done].
  Defined.

  Lemma realize : realizable read -> realizable decode.
  Proof.
    iIntros (Hread h Φ) "H". iMod (Hread _ _ with "H") as (b) "H".
    destruct (unpack b) as [x|]; [by iExists x|done].
  Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> X -> iProp Σ.
  Variable borrow : X -> iProp Σ.
  Variable raw : A -> B -> iProp Σ.
  Variable parts : B -> iProp Σ.
  Variable flatten : X -> B.
  Variable valid : H -> X -> Prop.

  (* A pure side condition may be needed when deriving the component
     loans, for example to decode a signed C count without truncation. *)
  Theorem reshape :
    (∀ x,unpack (flatten x) = Some x) ->
    (∀ h x,receive h x ⊣⊢ ⌜valid h x⌝ ∗ raw (prepare h) (flatten x)) ->
    (∀ x,borrow x ⊣⊢ parts (flatten x)) ->
    loan_spec runtime raw parts read -∗ loan_spec runtime receive borrow decode.
  Proof.
    intros Hpack Hinput Hparts. iIntros "#Hread !>" (h x w) "Ha Hw".
    iEval (rewrite Hinput) in "Ha". iDestruct "Ha" as "[%Hv Ha]".
    iApply (run_wand read with "(Hread Ha Hw)"). iIntros (b) "(-> & Hx & Hback & Hw)".
    rewrite Hpack Hparts. iFrame. iSplit; first done.
    iIntros "Hx". rewrite Hinput. iSplit; first done. by iApply "Hback".
  Qed.
End Shape.
