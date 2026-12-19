From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextEdge CacheProgram ExceptionFields.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase GraphHandles GraphTransition
  RegisteredAlias RegisteredContext Realization RealizeEffects Loan Argument.
Require SnakeEyes.Iris.ExceptionSlot.

(* A borrowed setter retains its input before exchanging the edge.
   Retaining and dropping are distinct even if both targets coincide. *)
Section Borrowed.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable f : Runtime.ExceptionFields.field.
  Variable write : W -> option Id -> W.
  Variable drop : binding Σ Id unit.
  Local Notation src := (owner site).
  Local Notation slot := (ExceptionSlot.value site m f).
  Local Notation state := (storage γ η site slot).
  Local Notation held := (accepted_ref (root γ)).
  Local Notation release := (ExceptionSlot.release_spec γ η site m f drop).
  Local Notation setter := (ExceptionSlot.setter γ η site m f write drop).

  Definition assign := loan_binding (graph_pin γ) (reindex_binding setter (pair src)).

  Lemma realize : realizable drop -> realizable assign.
  Proof.
    intros Hdrop. apply realize_loan; first apply realize_pin.
    apply realize_reindex. by apply ExceptionSlot.realize_setter.
  Qed.

  (* A null input to this program represents a deliberate clear. The
     caller supplies the translation from the source API argument. *)
  Theorem run_assign input w rs err v :
    (∀ x,v = Some x -> input = Some x) -> commit m f src v w (write w v) ->
    release -∗ held input -∗ state w rs err -∗ run assign v (λ _,
      held input ∗ ∃ t,⌜replace m f src v w err t⌝ ∗ state t rs err)%I.
  Proof.
    iIntros (Hselected Hcommit) "Hdrop Hi [Hw Hd]".
    iAssert (⌜available (heap site (slot w)) v⌝)%I as %Hlive.
    { destruct v as [x|]; last done. specialize (Hselected x eq_refl). subst input.
      iDestruct "Hw" as "[Hs _]". by iApply (root_live with "Hs Hi"). }
    iPoseProof (pin γ _ η w rs err v Hlive with "Hw") as "H".
    iApply (run_wand (graph_pin γ) with "H"). iIntros (y) "(-> & Hy & Hw)".
    have Hvalue : slot (write w v) = v := proj1 (proj2 Hcommit).
    iPoseProof (ExceptionSlot.set_counted γ η site m f write drop w rs err v Hvalue
      with "Hdrop Hy [Hw Hd]") as "H"; first by iFrame.
    iApply (run_wand setter with "H"). iIntros (_) "H".
    iDestruct "H" as (t Hrelease) "Hw". iFrame "Hi".
    iExists t. iFrame. iPureIntro. by exists (write w v).
  Qed.
End Borrowed.
