From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods ObjectCall Adoption.

Section Capture.
  Context {Σ : gFunctors} {W O E A H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable entry : binding Σ A V.

  Definition capture :=
    dispatch (λ a, invoke entry a (λ v, invoke (adopt runtime denotes owns) v finish)).

  (* A constructor, a stream lookup and a method call have different
     arguments but the same transfer of a successful result. *)
  Lemma run_capture a action w Q :
    run_effect runtime (owned_binding denotes owns entry) a action w Q -∗
    run_effect runtime capture a action w
      (λ out after, Q out after ∗ success_refs (held denotes owns) out).
  Proof.
    iIntros "H". iApply (run_wand entry with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hrun) "[Hin Hw]".
    iPoseProof (import_result runtime denotes owns v out after with "Href Hw") as "H".
    iApply (run_wand with "H"). iIntros (seen) "(-> & Hout & Hw)".
    iExists after. by iFrame.
  Qed.
End Capture.
