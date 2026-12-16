From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract LoanFrame OnFailure.

(* Retaining an independent linear resource through exception cleanup
   does not restrict which exception the handler can install. *)
Section Frame.
  Context {Σ : gFunctors} {W A E : Type}.
  Variable extra : iProp Σ.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable recover : A -> E -> W -> E -> W -> Prop.
  Variable handle : binding Σ (A * E) E.

  Lemma reserve_handler :
    handler_spec runtime input recover handle -∗
    handler_spec (reserved extra runtime) input recover handle.
  Proof.
    iIntros "#Hcall !>" (a old w) "Ha [Hextra Hw]".
    iApply (run_wand handle with "(Hcall Ha Hw)"). iIntros (e) "H".
    iDestruct "H" as (t Hstep) "[Ha Hw]". iExists t. by iFrame.
  Qed.
End Frame.
