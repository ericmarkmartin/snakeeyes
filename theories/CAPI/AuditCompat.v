From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text TuplePack BuildValue BuildPlan BuildUnits
  Audit AuditPlan.
From SnakeEyes.Iris Require Import Contract Audit.
From SnakeEyes.CAPI Require Import Reference AsciiConversion BuildInput BuildConverter BuildPlan
  Vararg Audit AuditPlan.
Require SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

(* Specialize the generic contract to the existing one-object call.
   This retains the caller's original reference on both paths, even
   though the active path creates a temporary owned reference. *)
Section ObjectCall.
  Context {W O C E : Type} `{!refinedcG Σ}.
  Variable audit : audit_model W O C E.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation pack := (TuplePack.pack (tuples (objects m))).
  Local Notation unbound := (null_error (objects m)).
  Local Notation profile := [Pointer VaList.Object].

  Definition object h item : plan (BuildPlan.input Σ W O E) := Arg (Object OCode h item) EndPlan.

  Lemma semantics h item event saved w out final :
    operation audit m event (object h item) saved w out final <->
    single audit pack unbound event item saved w out final.
  Proof.
    rewrite -object_equiv. by destruct item.
  Qed.

  Lemma loan h item w :
    returned audit runtime receiver owned (object h item) w ⊣⊢ live_argument receiver h item.
  Proof.
    rewrite /returned /Iris.AuditPlan.back /used /Iris.BuildCall.conditional.
    destruct (enabled audit w); by rewrite /after /before /= right_id.
  Qed.

  Theorem single_from_plan entry :
    api audit m runtime receiver owned profile entry -∗
    single_api audit runtime receiver pack unbound entry.
  Proof.
    iIntros "#Hapi !>" (s f h event item w saved _) "Hs Hf Hh Hw".
    iPoseProof (wp_call audit m runtime receiver owned profile entry s f [val_of_loc h]
      event (object h item) saved w with "Hapi Hs [Hf] [Hh] Hw") as "H".
    - done.
    - constructor; done.
    - iSplit; first by iPureIntro; change (78 ∉ ([79] : text)); set_solver.
      iSplit; first done. iExact "Hf".
    - by rewrite /before /= right_id.
    - iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (out final [Hr Hrun]) "(Hs & [_ [_ Hf]] & Hh & Hw)".
      iEval (rewrite loan) in "Hh". iExists out. iFrame "Hs Hf Hh".
      iSplit; first done. iExists final. iFrame. iPureIntro. by apply (semantics h).
  Qed.
End ObjectCall.
