From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Loan LoanList.
From SnakeEyes.CAPI Require Import HandleTable CheckedHandle.

Section Guard.
  Context {Id : Type} {Σ : gFunctors}.
  Variable tab : table Id.
  Local Notation guarded := (checked_read (Σ:=Σ) tab).
  Local Notation total := (read_pointer (Σ:=Σ) tab).
  Definition mapped (p : loc) := p = address tab (decode tab p).

  Lemma mapped_iff p : mapped p <-> ∃ x, p = address tab x.
  Proof.
    split; first by intros Hp; exists (decode tab p).
    intros [x ->]. by rewrite /mapped inverse.
  Qed.

  Lemma no_null args : Forall mapped args -> NULL_loc ∉ args.
  Proof.
    intros Hargs Hnull. rewrite Forall_forall in Hargs. specialize (Hargs _ Hnull).
    apply mapped_iff in Hargs as [x Heq]. apply (nonnull tab x). by rewrite -Heq.
  Qed.

  (* This is a precondition on all words, including aliases. Once
     discharged, replacing the total decoder changes no result. *)
  Lemma read_domain args Φ :
    run (list_binding guarded) args Φ ⊣⊢
      ⌜Forall mapped args⌝ ∗ run (list_binding total) args Φ.
  Proof.
    revert Φ. induction args as [|p args IH]; intros Φ.
    - rewrite /list_binding /=. iSplit; last by iIntros "[_ $]".
      iIntros "$". iPureIntro. constructor.
    - set k := λ xs, Φ (decode tab p :: xs).
      change ((⌜mapped p⌝ ∗ run (list_binding guarded) args k)%I ⊣⊢
        ⌜Forall mapped (p :: args)⌝ ∗ run (list_binding total) args k).
      rewrite IH Forall_cons. iSplit.
      + iIntros "(%Hp & %Hs & $)". done.
      + iIntros "[[%Hp %Hs] $]". by iFrame.
  Qed.

  Lemma service_domain {V} (next : binding Σ (list Id) V) args Φ :
    run (loan_binding (list_binding guarded) next) args Φ ⊣⊢
      ⌜Forall mapped args⌝ ∗ run (loan_binding (list_binding total) next) args Φ.
  Proof. apply (read_domain args (λ xs, run next xs Φ)). Qed.
End Guard.
