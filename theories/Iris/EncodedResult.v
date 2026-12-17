From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract ObjectCall Realization GuardedUnary.

(* Giving the caller a logical result also gives it the resources which
   witness its representation. Decoding need not be a function. For
   example, NULL can represent absence or a pending exception. *)
Section Encoding.
  Context {Σ : gFunctors} {H V X : Type}.
  Variable evidence : X -> V -> iProp Σ.
  Variable entry : binding Σ H V.

  Definition logical : binding Σ H X.
  Proof.
    refine {| run := λ h Φ,run entry h (λ v,∃ x,evidence x v ∗ Φ x)%I |}.
    iIntros (h Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (x) "[He Hx]". iExists x. iFrame "He". by iApply "Hk".
  Defined.

  Lemma realize : realizable entry -> realizable logical.
  Proof.
    iIntros (Hentry h Φ) "H". iMod (Hentry h _ with "H") as (v x) "[_ Hx]".
    by iExists x.
  Qed.
End Encoding.

Section Objects.
  Context {Σ : gFunctors} {H O V K E : Type}.
  Variable denotes : V -> option K -> Prop.
  Variable owns : K -> O -> iProp Σ.
  Variable entry : binding Σ H V.

  Lemma owned_run h (Φ : api_result O E -> iProp Σ) :
    run (logical (result_reference denotes owns) entry) h Φ =
    run (owned_binding denotes owns entry) h Φ.
  Proof. reflexivity. Qed.
End Objects.

Section Guard.
  Context {Σ : gFunctors} {W H A V R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : H -> A -> iProp Σ.
  Variable evidence : api_result R E -> V -> iProp Σ.
  Variable valid : W -> A -> Prop.
  Variable action : A -> effect W R E.
  Variable entry : binding Σ H V.

  Lemma guarded_equiv :
    guarded_unary runtime input valid action (logical evidence entry) ⊣⊢
    (□ ∀ h x w,⌜valid w x⌝ -∗ input h x -∗ runtime w None -∗
      run entry h (λ v,input h x ∗ ∃ out t,⌜action x w out t⌝ ∗
        evidence out v ∗ runtime t (pending out)))%I.
  Proof.
    iSplit; iIntros "#H !>" (h x w Hv) "Ha Hw";
      iPoseProof ("H" $! h x w with "[//] Ha Hw") as "Hrun";
      iApply (run_wand entry with "Hrun"); iIntros (v) "Hpost".
    - iDestruct "Hpost" as (out) "[He Hpost]".
      iDestruct "Hpost" as (t Hstep) "[$ Hw]". iExists out,t. by iFrame.
    - iDestruct "Hpost" as "[Ha Hpost]". iDestruct "Hpost" as (out t Hstep) "[He Hw]".
      iExists out. iFrame "He". iExists t. by iFrame.
  Qed.
End Guard.
