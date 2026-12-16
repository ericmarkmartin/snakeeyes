From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Contract Effects Methods ObjectCall Publication
  Realization RealizeOwned RealizeEffects.

(* A logical handle identifies its referent directly. A caller running a
   realizable binding can recover the reference that publication put in
   that handle, alongside the resources lent to the call. *)
Section Execution.
  Context {Σ : gFunctors} {W O E A : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation owned := (owned_binding (E:=E) (@eq (option O)) (logical_handle hold)).

  Lemma realize_logical (entry : binding Σ A (api_result O E)) :
    realizable entry -> realizable (publish_binding entry publish_logical).
  Proof.
    intros Hentry. apply realize_publication; first done.
    by iIntros (out Φ) "H"; iExists _.
  Qed.

  Lemma execute_published (entry : binding Σ A (option O)) a action w out after
      (resources : api_result O E -> W -> iProp Σ) :
    realizable entry -> effect_at action w out after ->
    run_effect runtime (owned entry) a action w resources ==∗
    resources out after ∗ success_refs hold out ∗ runtime after (pending out).
  Proof.
    iIntros (Hreal Hknown) "H".
    iMod (run_owned _ _ entry a _ Hreal with "H") as (answer v) "[Href H]".
    iDestruct "H" as (last Hrun) "[Hresources Hw]".
    apply Hknown in Hrun as [-> ->]. iFrame.
    destruct out as [y|e]; last done. iDestruct "Href" as (h) "[_ [_ $]]". done.
  Qed.

  Lemma execute_returning (entry : binding Σ A (option O)) a action x w out after :
    realizable entry -> effect_at action w out after ->
    run_effect runtime (owned entry) a action w (λ _ _, logical_handle hold x x) ==∗
    hold x ∗ success_refs hold out ∗ runtime after (pending out).
  Proof.
    iIntros (Hreal Hknown) "H".
    iMod (execute_published _ _ _ _ _ _ _ Hreal Hknown with "H") as "[[_ $] $]". done.
  Qed.
End Execution.
