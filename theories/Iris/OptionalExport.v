From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan OperatorPhase
  Publication OptionalPublication OptionalObject Realization RealizeEffects.

(* Entry and return handles can have different representations. The
   input loan is restored on all three paths. Only a hit supplies a
   root to publish, even if a miss and an error share the same value. *)
Section Export.
  Context {Σ : gFunctors} {W X A O E V H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> X -> iProp Σ.
  Variable borrow : X -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable action : X -> effect W (option O) E.
  Variable resolve : binding Σ A X.
  Variable entry : binding Σ X (api_result (option O) E).
  Variable publish : binding Σ (api_result (option O) E) V.
  Definition optional_export := loan_binding resolve (publish_binding entry publish).

  Lemma realize_export :
    realizable resolve -> realizable entry -> realizable publish -> realizable optional_export.
  Proof. intros Hr He Hp. apply realize_loan; first done. by apply realize_publication. Qed.

  Theorem publish_optional_loan :
    loan_spec runtime input borrow resolve -∗
    loan_operation runtime borrow (accepted_ref hold) action entry -∗
    optional_publication_spec runtime hold denotes owns publish -∗
    optional_spec runtime input denotes owns action optional_export.
  Proof.
    iIntros "#Hloan #Hread #Hpub !>" (p x w) "Hp Hw".
    iApply (run_wand resolve with "(Hloan Hp Hw)"). iIntros (y) "(-> & Hx & Hclose & Hw)".
    iApply (run_wand entry with "(Hread Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "[[Hx Hv] Hw]".
    iApply (run_wand publish with "(Hpub Hv Hw)"). iIntros (v) "[Hv Hw]".
    iSplitL "Hx Hclose"; first by iApply "Hclose".
    iExists out,after. iFrame "Hw". iSplit; [done|by destruct out].
  Qed.
End Export.
