From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Sequences Decision DecisionWP
  DecisionObject ReturnObject ProjectionRoots SequenceImport Select SelectUpdate TruthSequence.

Section Roots.
  Context `{Countable Id}.
  Variable outside : gmultiset Id.
  Variable fault x y : Id.
  Definition operand_roots := projection_roots outside fault x ⊎ {[+ y +]}.

  (* A result root or a pending exception replaces both local roots.
     This is a multiset identity even when all identities coincide. *)
  Lemma operand_balance z :
    (operand_roots ⊎ {[+ z +]}) ∖ {[+ y +]} ∖ {[+ x +]} =
      projection_roots outside fault z.
  Proof. unfold operand_roots, projection_roots. multiset_solver. Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation store := (sequence_store γ η).
  Local Notation snapshot := (sequence_snapshot γ η).
  Local Notation delivered := (projection_ownership γ η outside fault).

  Definition operand_ownership w :=
    (store w operand_roots ∗ root γ fault ∗ root γ x ∗ root γ y)%I.

  Lemma close_operands w z :
    store w (operand_roots ⊎ {[+ z +]}) -∗
    root γ fault -∗ root γ x -∗ root γ y -∗ root γ z ==∗ delivered w z.
  Proof.
    iIntros "Hs Hfault Hx Hy Hz".
    iMod (release_sequence_root with "Hs Hy") as "Hs".
    iMod (release_sequence_root with "Hs Hx") as "Hs".
    iEval (rewrite operand_balance) in "Hs". by iFrame.
  Qed.

  Context {Slot F : Type} (m : runtime_model (sequence_state Id) Id Slot F).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token δ).
  Local Notation active := (return_model m).
  Implicit Types (w : sequence_state Id).

  Lemma wp_selected_return w i z (Φ : outcome Id -> iProp Σ) :
    [y;x] !! i = Some z ->
    token ((w,None),None) -∗ operand_ownership (storage w) -∗
    (token ((w,Some z),None) -∗ delivered (storage w) z -∗ Φ (Returned 0%Z)) -∗
    program_wp active δ (Running [y;x] (ReturnObject i)) Φ.
  Proof.
    iIntros (Hi) "Ht (Hs & Hfault & Hx & Hy) HK".
    iApply (wp_call active δ [y;x] PublishResult i z); first done.
    iExists (w,None). iFrame "Ht". iSplit.
    { iPureIntro. by exists (Returned tt), (w,Some z). }
    iIntros (out after [_ [-> ->]]) "Ht".
    iDestruct (sequence_root_live with "Hs Hx") as %Hx.
    iDestruct (sequence_root_live with "Hs Hy") as %Hy.
    have Hz : live (objects w) z.
    { have Hin : z ∈ [y;x] by eapply list_elem_of_lookup_2.
      rewrite elem_of_cons list_elem_of_singleton in Hin. by destruct Hin as [-> | ->]. }
    iMod (root_from_sequence _ _ _ _ z Hz with "Hs") as "[Hs Hz]".
    iModIntro. iApply (wp_constant with "Ht"). iIntros "Ht".
    iMod (close_operands with "Hs Hfault Hx Hy Hz") as "Hs".
    iModIntro. by iApply ("HK" with "Ht Hs").
  Qed.

  Section Test.
    Variable limit : Z.
    Variable table : gmap Id boolean_method.
    Local Notation ask := (question limit fault table).
    Local Notation query := (result_query ask).

    Definition selected_post how w status :=
      (∃ r after, let out := operand_result how x y r in
        ⌜ask tt x w r after ∧ status = result_status out⌝ ∗
        token ((after,result_channel out),pending_error out) ∗
        delivered (storage after) (output_identity out) ∗ snapshot (storage after))%I.

    Theorem wp_select how w hd family items :
      consistent (storage w) ->
      payloads (storage w) !! x = Some (hd,Published family items) ->
      test_enabled table w x family ->
      token ((w,None),None) -∗ operand_ownership (storage w) -∗ snapshot (storage w) -∗
      decision_wp active query δ (enter [y;x] [] (short_circuit how tt)) (selected_post how w).
    Proof.
      iIntros (Hvalid Hrow Hen) "Ht (Hs & Hfault & Hx & Hy) Hsnap".
      iApply (wp_if_object active query δ [y;x] [] tt 1 x); first done.
      iExists (w,None). iFrame "Ht". iSplit.
      { iPureIntro. destruct (question_progress limit fault table w x hd family items Hvalid Hrow Hen)
          as (out & after & Hstep).
        by exists out, (after,None). }
      iIntros (r [after channel] [_ [Hstep Hch]]) "Ht". simpl in Hch. subst channel.
      destruct (question_change limit fault table w x hd family items Hvalid Hrow r after Hstep)
        as [Herror (ys & Hchange)].
      iMod (update_snapshot limit fault w x hd family items Hvalid Hrow γ η _ _ _ Hchange
        with "Hx Hs Hsnap") as "(Hx & Hs & Hsnap)".
      destruct r as [b|e].
      - iModIntro. destruct b; iApply wp_execute.
        + iApply (wp_selected_return after _ (operands how x y).1
            with "Ht [$Hs $Hfault $Hx $Hy]"); first by destruct how.
          iIntros "Ht Hs". iExists (Returned true), after. by iFrame.
        + iApply (wp_selected_return after _ (operands how x y).2
            with "Ht [$Hs $Hfault $Hx $Hy]"); first by destruct how.
          iIntros "Ht Hs". iExists (Returned false), after. by iFrame.
      - have Hef := Herror e eq_refl. subst e.
        iDestruct (sequence_root_live with "Hs Hfault") as %Hlive.
        iMod (root_from_sequence _ _ _ _ fault Hlive with "Hs") as "[Hs He]".
        iMod (close_operands with "Hs Hfault Hx Hy He") as "Hs".
        iModIntro. iApply wp_execute. iApply program_finished.
        iExists (Raised fault), after. by iFrame.
    Qed.
  End Test.
End Roots.
