From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OptionalCheck.
From SnakeEyes.Iris Require Import Contract OptionalObject OptionalCheck.
From SnakeEyes.CAPI Require Import Forward Binding Reference Exception Status OptionalObject
  OptionalStatus.

Section Client.
  Context `{!refinedcG Σ} {W O E A X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> X -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable action : X -> effect W (option O) E.
  Variable exception_type : W -> E -> loc.
  Variable call : A -> expr.

  Definition checked_post p x w v :=
    (input p x ∗ ∃ out after,
      ⌜check_action release (action x) w out after⌝ ∗ int_result runtime bool_code out after v)%I.

  (* The shape checker is independent of the API's call convention.
     The equality for [call p] connects that convention to the actual
     arguments loaded from the generated frame. *)
  Theorem wp_classify params local fn client api drop probe p vs x w :
    checks_optional params local fn api drop probe -> Forall2 well_typed vs params ->
    call p = Call (Val api) (Val <$> vs) ->
    fntbl_entry client fn -∗
    optional_spec runtime input pointer_value owned action (projected_binding call id) -∗
    decref_spec runtime owned release drop -∗
    occurred_spec runtime exception_type probe -∗
    test_objects owned -∗ test_indicator runtime exception_type -∗
    input p x -∗ runtime w None -∗
    WP Call (Val client) (Val <$> vs) {{ checked_post p x w }}.
  Proof.
    iIntros (Hshape Hargs Hcall) "Hfn Hget Hdrop Hprobe Htest Hind Hp Hw".
    iApply (wp_optional_status _ _ _ _ _ _ _ _ _ Hshape Hargs with "Hfn").
    rewrite -Hcall.
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (test_strong owned with "Htest") as "Htest".
    iPoseProof (test_occurred runtime exception_type probe with "Hprobe Hind") as "Hprobe".
    iPoseProof (run_checked runtime input pointer_value owned release action
      pointer_test pointer_test (drop_call drop) (indicator_entry probe)
      (projected_binding call id) p x w with "Hget Hdrop Hprobe Htest Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (z) "[$ H]".
    iDestruct "H" as (out after Hstep) "[-> Hw]".
    iExists out,after. iSplit; first done.
    destruct out as [[|]|e]; by iFrame.
  Qed.
End Client.
