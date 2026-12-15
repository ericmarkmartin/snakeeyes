From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Reference Publication.

(* A successful miss carries no new root. Its external representation
   can be the same absent value as an exception. *)
Section Optional.
  Context {Σ : gFunctors} {W O E V H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Local Notation result := (api_result (option O) E).

  Definition optional_publication_spec (publish : binding Σ result V) : iProp Σ :=
    (□ ∀ out w, success_refs (accepted_ref hold) out -∗ runtime w (pending out) -∗
      run publish out (λ value, optional_owned denotes owns
        (match out with Returned item => item | Raised _ => None end) value ∗
        runtime w (pending out)))%I.

  Definition optional_publisher (absent : V) (publish : binding Σ (api_result O E) V)
      : binding Σ result V.
  Proof.
    refine {| run := λ out Φ, match out with
    | Returned (Some obj) => run publish (Returned obj) Φ
    | Returned None => Φ absent
    | Raised e => run publish (Raised e) Φ
    end |}.
    iIntros ([[obj|]|e] Φ Ψ) "H Hk"; [|by iApply "Hk"|]; by iApply (run_wand with "H Hk").
  Defined.

  Lemma publish_optional absent publish :
    denotes absent None -> publication_spec runtime hold denotes owns publish -∗
    optional_publication_spec (optional_publisher absent publish).
  Proof.
    intros Hnone. iIntros "#H !>" ([[obj|]|e] w) "Href Hw".
    - by iApply ("H" $! (Returned obj) w with "Href Hw").
    - by iFrame.
    - by iApply ("H" $! (Raised e) w with "Href Hw").
  Qed.
End Optional.
