From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ProductDrop.
From SnakeEyes.Iris Require Import Contract Bind Argument Loan ResultLoan OperatorPhase
  LengthConversion Realization RealizePublication RealizeHint.

Section Drop.
  Context {Σ : gFunctors} {W E A B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable left : A -> iProp Σ.
  Variable right : B -> iProp Σ.
  Variable first : binding Σ A unit.
  Variable second : binding Σ B unit.

  Definition both : binding Σ (A * B) unit := dispatch (λ p,
    invoke first p.1 (λ _,invoke second p.2 finish)).

  Definition opt := optional_binding first (identity_binding (A:=unit)).

  Lemma drop_both release close :
    drop_value_spec runtime left release first -∗
    drop_value_spec runtime right close second -∗
    drop_value_spec runtime (together left right) (combine release close) both.
  Proof.
    iIntros "#Hfirst #Hsecond !>" ([a b] err s) "[Ha Hb] Hw".
    iApply (run_wand first with "(Hfirst Ha Hw)"). iIntros (_) "H".
    iDestruct "H" as (u Hfirst) "Hw".
    iApply (run_wand second with "(Hsecond Hb Hw)"). iIntros ([]) "H".
    iDestruct "H" as (t Hsecond) "Hw". iExists t. iFrame. iPureIntro. by exists u.
  Qed.

  Lemma drop_optional release :
    drop_value_spec runtime left release first -∗
    drop_value_spec runtime (accepted_ref left) (optional release) opt.
  Proof.
    iIntros "#Hfirst !>" ([a|] err s) "Ha Hw".
    - by iApply ("Hfirst" with "Ha Hw").
    - iExists s. by iFrame.
  Qed.

  Lemma realize_both : realizable first -> realizable second -> realizable both.
  Proof.
    iIntros (Hf Hg [a b] Φ) "H". iMod (Hf a _ with "H") as (_) "H". by iApply (Hg b).
  Qed.

  Lemma realize_opt : realizable first -> realizable opt.
  Proof. intros Hf. apply realize_optional_binding; first done. apply realize_identity. Qed.
End Drop.
