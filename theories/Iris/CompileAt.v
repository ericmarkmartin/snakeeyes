From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Compilation CompilerStages.
From SnakeEyes.Iris Require Import Contract Argument Loan Compilation.

Section CompileAt.
  Context {Σ : gFunctors} {W A O E T S M : Type}.
  Variable m : compiler W A O E T.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable mode : M -> option start -> Prop.
  Variable entry : binding Σ (S * S * M) (api_result O E).

  Definition fixed flag := reindex_binding entry (λ p : S * S,(p,flag)).
  Definition action kind (a : inputs) := Compilation.compile m a.1 a.2 kind.

  (* A known call site needs only its selected mode. An implementation
     accepting all selectors can assemble the original API contract. *)
  Theorem at_modes :
    compile_spec m runtime bytes mode entry ⊣⊢
    (□ ∀ flag kind,⌜mode flag kind⌝ -∗ unary_spec runtime
      (pair_resources bytes bytes) (action kind) (fixed flag))%I.
  Proof.
    iSplit.
    - iIntros "#H !>" (flag kind Hv) "!>". iIntros ([p q] [source filename] w) "[Hp Hq] Hw".
      by iApply ("H" $! p q flag source filename kind w with "[//] Hp Hq Hw").
    - iIntros "#H !>" (p q flag source filename kind w Hv) "Hp Hq Hw".
      iPoseProof ("H" $! flag kind with "[//]") as "#Hmode".
      iApply ("Hmode" $! (p,q) (source,filename) w with "[Hp Hq] Hw"). by iFrame.
  Qed.

  Lemma select flag kind :
    mode flag kind ->
    compile_spec m runtime bytes mode entry -∗
    unary_spec runtime (pair_resources bytes bytes) (action kind) (fixed flag).
  Proof. intros Hv. rewrite at_modes. iIntros "#H". by iApply "H". Qed.
End CompileAt.
