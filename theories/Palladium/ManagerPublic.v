From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import Contract ContextManager.
From SnakeEyes.Palladium Require Import PublicBinding.

Section Context.
  Context {Σ : gFunctors} {V W Slot Slot' A E : Type} `{Countable Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable public : context_model W Id Slot E.
  Variable concrete : context_model V Id Slot' E.
  Variable body : Id -> effect W A E.
  Variable actual : Id -> effect V A E.
  Variable runtime : V -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable carry : A -> iProp Σ.

  (* A saved manager and the block result have the same logical
     ownership across the boundary. The caller need not see the
     state representation the actual handler scopes use. *)
  Theorem project_context_spec entry :
    (∀ x v r u, valid v -> with_context concrete actual x v r u ->
      with_context public body x (view v) r (view u) ∧ valid u) ->
    context_spec concrete runtime hold actual carry entry -∗
    context_spec public (public_state view valid runtime) hold body carry entry.
  Proof.
    intros Hstep. iIntros "#Hspec !>" (x w) "Hx Hstate".
    iDestruct "Hstate" as (v [<- Hv]) "Hv".
    iApply (run_wand with "(Hspec Hx Hv)"). iIntros (r) "H".
    iDestruct "H" as (u Hrun) "[Hr Hu]".
    destruct (Hstep x v r u Hv Hrun) as [Habstract Hu].
    iExists (view u). iFrame "Hr". iSplit; first done. by iApply package_state.
  Qed.
End Context.
