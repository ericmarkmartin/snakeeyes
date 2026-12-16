From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Realization BindingScope.

(* For a terminating logical operation we may retain a resource of
   the realized result, even when the logical result type hides it.
   As with [realizable], this is a premise on the underlying service. *)
Definition realizes_with {Σ A B} (entry : binding Σ A B) (Q : B -> iProp Σ) :=
  ∀ a Φ, run entry a Φ ==∗ ∃ b, Q b ∗ Φ b.

Section Results.
  Context {Σ : gFunctors} {A B : Type}.
  Variable entry : binding Σ A B.
  Variable Q : B -> iProp Σ.

  Lemma realize_forget :
    realizes_with entry Q -> realizable entry.
  Proof.
    iIntros (Hentry a Φ) "H". iMod (Hentry a _ with "H") as (b) "[_ H]".
    by iExists b.
  Qed.

  Lemma realize_scope_with :
    realizes_with entry Q -> realizes_with (scoped entry) Q.
  Proof.
    iIntros (Hentry a Φ) "H". iMod "H".
    iMod (Hentry a _ with "H") as (b) "[HQ H]". iMod "H". iExists b. by iFrame.
  Qed.

  Context {Handle Id E : Type}.
  Variable denotes : B -> option Handle -> Prop.
  Variable owns : Handle -> Id -> iProp Σ.

  Lemma realize_reference :
    realizable entry ->
    realizes_with (owned_binding (E:=E) denotes owns entry)
      (λ out, ∃ v, result_reference denotes owns out v)%I.
  Proof.
    iIntros (Hentry a Φ) "H". iMod (Hentry a _ with "H") as (v out) "[Hv H]".
    iExists out. iFrame "H". by iExists v.
  Qed.
End Results.

Lemma realize_effect_at {Σ : gFunctors} {A B W E : Type}
    (runtime : W -> option E -> iProp Σ)
    (entry : binding Σ A (api_result B E)) R a action w answer next Q :
  realizes_with entry R -> effect_at action w answer next ->
  run_effect runtime entry a action w Q ==∗ R answer ∗ Q answer next ∗ runtime next (pending answer).
Proof.
  iIntros (Hentry Htrace) "H". iMod (Hentry a _ with "H") as (out) "[Hr H]".
  iDestruct "H" as (after Hstep) "[Hq Hw]".
  destruct (proj1 (Htrace out after) Hstep) as [-> ->]. by iFrame.
Qed.
