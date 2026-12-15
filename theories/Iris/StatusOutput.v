From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Reference Methods OperatorPhase Publication
  OptionalPublication.

(* A binding can publish an optional handle and a separate status. The
   status can distinguish a successful miss from an error even when the
   two share the same absent value. *)
Section Output.
  Context {Σ : gFunctors} {A R V H O : Type}.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable status : R -> Z.
  Variable item : R -> option O.

  Definition status_output (entry : binding Σ A (Z * V)) : binding Σ A R.
  Proof.
    refine {| run := λ p Φ, run entry p (λ pair, ∃ out,
      ⌜pair.1 = status out⌝ ∗ optional_owned denotes owns (item out) pair.2 ∗ Φ out)%I |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (pair) "H".
    iDestruct "H" as (out He) "[Hv H]". iExists out. iSplit; first done.
    iFrame "Hv". by iApply "Hk".
  Defined.

  Definition status_publisher (publish : binding Σ R V) : binding Σ R (Z * V).
  Proof.
    refine {| run := λ out Φ, run publish out (λ value, Φ (status out, value)) |}.
    iIntros (out Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (value) "H". by iApply "Hk".
  Defined.
End Output.

Section Publish.
  Context {Σ : gFunctors} {W A V H O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Local Notation result := (api_result (option O) E).
  Variable status : result -> Z.
  Local Notation item := (λ out : result, (encode_result id None out).1).

  Lemma publish_optional_run entry publish (p : A) action w
      (resources : result -> W -> iProp Σ) :
    optional_publication_spec runtime hold denotes owns publish -∗
    run_effect runtime entry p action w
      (λ out after, resources out after ∗ success_refs (accepted_ref hold) out) -∗
    run_effect runtime (status_output denotes owns status item
      (publish_binding entry (status_publisher status publish))) p action w resources.
  Proof.
    iIntros "#Hpub H". iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[HR Hout] Hw]".
    iApply (run_wand publish with "(Hpub Hout Hw)"). iIntros (v) "[Hv Hw]".
    iExists out. iSplit; first done. iSplitL "Hv"; first by destruct out.
    iExists after. by iFrame.
  Qed.
End Publish.
