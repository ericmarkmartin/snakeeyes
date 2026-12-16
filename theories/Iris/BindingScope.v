From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Realization ObjectCall.

(* A logical implementation may change ghost ownership on entry and
   again on return. These are ordinary basic updates, with no access
   to invariants or an extra logical step. *)
Section Updates.
  Context {Σ : gFunctors} {A B : Type}.
  Variable entry : binding Σ A B.

  Definition scoped : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (|==> run entry a (λ b, |==> Φ b))%I |}.
    iIntros (a Φ Ψ) "H Hk". iMod "H". iModIntro.
    iApply (run_wand with "H"). iIntros (b) "H". iMod "H".
    iModIntro. by iApply "Hk".
  Defined.

  Lemma lift_scope a Φ : run entry a Φ -∗ run scoped a Φ.
  Proof.
    iIntros "H". iModIntro. iApply (run_wand with "H"). by iIntros (b) "$".
  Qed.

  Theorem realize_scoped : realizable entry -> realizable scoped.
  Proof.
    iIntros (Hentry a Φ) "H". iMod "H".
    iMod (Hentry a _ with "H") as (b) "H". iExists b. done.
  Qed.
End Updates.

Definition absorbs_updates {Σ A B} (entry : binding Σ A B) :=
  ∀ a Φ, run (scoped entry) a Φ ⊣⊢ run entry a Φ.

Section Composition.
  Context {Σ : gFunctors} {A B : Type}.
  Variable entry : binding Σ A B.

  Lemma scope_idempotent : absorbs_updates (scoped entry).
  Proof.
    iIntros (a Φ). iSplit; last by iApply lift_scope.
    iIntros "H". iMod "H". iMod "H". iModIntro.
    iApply (run_wand with "H"). iIntros (b) "H". by iMod "H".
  Qed.

  Theorem scoped_exact : realizable (scoped entry) <-> realizable entry.
  Proof.
    split; last apply realize_scoped.
    iIntros (Hscope a Φ) "H". iApply Hscope. by iApply lift_scope.
  Qed.

  Lemma owned_scope {H O E} denotes (owns : H -> O -> iProp Σ) :
    absorbs_updates entry ->
    absorbs_updates (owned_binding (E:=E) denotes owns entry).
  Proof.
    intros Hentry a Φ. iSplit; last by iApply lift_scope.
    iIntros "H". iEval (rewrite /owned_binding /= -(Hentry _ _)).
    iMod "H". iModIntro. iApply (run_wand entry with "H").
    iIntros (v) "Hv". iDestruct "Hv" as (out) "[Href H]".
    iMod "H". iModIntro. iExists out. by iFrame.
  Qed.
End Composition.
