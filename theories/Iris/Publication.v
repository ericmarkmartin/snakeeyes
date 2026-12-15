From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Methods.

(* A publisher converts a successful logical reference into a handle
   that owns it. On failure, it produces the binding's absent value and
   preserves the pending exception. This final step preserves the world. *)
Section Publication.
  Context {Σ : gFunctors} {W A O E V H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition publication_spec (publish : binding Σ result V) : iProp Σ :=
    (□ ∀ out w, success_refs hold out -∗ runtime w (pending out) -∗
      run publish out (λ value,
        result_reference denotes owns out value ∗ runtime w (pending out)))%I.

  Definition publish_binding (entry : binding Σ A result)
      (publish : binding Σ result V) : binding Σ A V.
  Proof.
    refine {| run := λ arg Φ, run entry arg (λ out, run publish out Φ) |}.
    iIntros (arg Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (out) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma publish_run entry publish arg action w (resources : result -> W -> iProp Σ) :
    publication_spec publish -∗
    run_effect runtime entry arg action w
      (λ out after, resources out after ∗ success_refs hold out) -∗
    run_effect runtime (owned_binding denotes owns (publish_binding entry publish))
      arg action w resources.
  Proof.
    iIntros "#Hpub Hentry". iApply (run_wand entry with "Hentry"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "([Hres Hout] & Hw)".
    iApply (run_wand publish with "(Hpub Hout Hw)"). iIntros (value) "[Href Hw]".
    iExists out. iFrame "Href". iExists after. by iFrame.
  Qed.
End Publication.

Section LogicalHandles.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.

  Definition logical_handle (h x : O) : iProp Σ := (⌜h = x⌝ ∗ hold x)%I.

  Definition publish_logical : binding Σ (api_result O E) (option O).
  Proof.
    refine {| run := λ out Φ, Φ (match out with Returned x => Some x | Raised _ => None end) |}.
    iIntros (out Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Lemma logical_publication :
    ⊢ publication_spec runtime hold (@eq (option O)) logical_handle publish_logical.
  Proof.
    iIntros "!>" ([x|e] w) "Hout Hw"; iFrame "Hw".
    - iExists x. by iFrame.
    - done.
  Qed.
End LogicalHandles.
