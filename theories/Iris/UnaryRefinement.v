From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.

Section UnaryRefinement.
  Context {Σ : gFunctors} {W O H R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Implicit Types (source target : O -> effect W R E)
    (entry : binding Σ H (api_result R E)).

  (* A caller may know a refinement only at its current object and
     world, for instance because a result is in range. Keep both the
     final world and the pending exception unchanged. *)
  Lemma run_unary_as source target entry p x w :
    (forall out after, source x w out after -> target x w out after) ->
    unary_spec runtime receiver source entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (unary_post runtime receiver target p x w).
  Proof.
    iIntros (Hstep) "Hapi Hp Hw".
    iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hsource) "Hp Hw". iExists after. iFrame. by iPureIntro; apply Hstep.
  Qed.

  Lemma unary_refines source target entry :
    (forall x w out after, source x w out after -> target x w out after) ->
    unary_spec runtime receiver source entry -∗ unary_spec runtime receiver target entry.
  Proof.
    intros Hstep. iIntros "#Hapi !>" (p x w) "Hp Hw".
    by iApply (run_unary_as source target entry p x w (Hstep x w) with "Hapi Hp Hw").
  Qed.

  Lemma unary_equivalent source target entry :
    (forall x w out after, source x w out after <-> target x w out after) ->
    unary_spec runtime receiver source entry ⊣⊢ unary_spec runtime receiver target entry.
  Proof.
    intros Hstep. iSplit; iApply unary_refines; intros x w out after; by apply Hstep.
  Qed.
End UnaryRefinement.
