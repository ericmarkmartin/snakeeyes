From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Contract Realization ArgumentList Loan LoanList
  Ownership VectorArguments.

Section Resolution.
  Context {Σ : gFunctors} {Handle A : Type}.
  Variable read : binding Σ Handle A.

  Lemma realize_list_binding :
    realizable read -> realizable (list_binding read).
  Proof.
    intros Hread args. induction args as [|p tail IH]; iIntros (Φ) "H".
    - by iExists [].
    - iMod (Hread p _ with "H") as (x) "H". iMod (IH _ with "H") as (xs) "H".
      by iExists (x :: xs).
  Qed.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : Handle -> A -> iProp Σ.
  Variable hold : A -> iProp Σ.
  Variable P : W -> A -> Prop.

  Definition readable : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ ⌜P w x⌝)%I.

  (* The decoder sees the actual words, with repetitions. Resolve
     each against the caller's loans and restore its permission before
     the next read. No simultaneous duplicate ownership is needed. *)
  Lemma resolve_covered args loans w :
    covers loans args ->
    loan_spec runtime receive hold read -∗ readable -∗
    borrowed_list receive loans -∗ runtime w None -∗
    run (list_binding read) args.*1 (λ xs,
      ⌜xs = args.*2 ∧ Forall (P w) xs⌝ ∗ borrowed_list receive loans ∗ runtime w None).
  Proof.
    induction args as [|[p x] args IH].
    - iIntros (_) "_ _ Hl Hw". iFrame. iPureIntro. split; [done|constructor].
    - iIntros (Hcover) "#Hread #Hfact Hl Hw".
      iDestruct (borrowed_argument receive _ _ p x Hcover with "Hl") as "[Hp Hrestore]";
        first by left.
      iApply (run_wand read with "(Hread Hp Hw)").
      iIntros (a) "(-> & Hx & Hclose & Hw)".
      iDestruct ("Hfact" with "Hx Hw") as %Hx.
      iDestruct ("Hrestore" with "(Hclose Hx)") as "Hl".
      iPoseProof (IH with "Hread Hfact Hl Hw") as "H".
      { intros y Hy. apply Hcover. by right. }
      iApply (run_wand (list_binding read) with "H").
      iIntros (ys) "(%Hys & $ & $)". destruct Hys as [-> Hys].
      iPureIntro. split; [done|by constructor].
  Qed.
End Resolution.

Lemma read_live `{Countable Id, !objectsG Σ Id} {W E : Type} γ
    (heap : W -> object_heap Id) (rest : W -> option E -> iProp Σ) :
  ⊢ readable (vector_runtime γ heap rest) (root γ) (λ w, live (heap w)).
Proof.
  iIntros "!>" (x w) "Hx Hw". iDestruct "Hw" as (rs) "[Hs _]".
  by iApply (root_live with "Hs Hx").
Qed.
