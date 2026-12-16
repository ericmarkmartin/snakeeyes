From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Truth Memory Indexed SequenceStorage Objects CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership Size RootList.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodExamples TruthAppend Select SelectReport.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool
  SequenceCheck Increment ListTake ListAppend ListRollback ListGrow ListServices TruthDispatch.
From SnakeEyes.Examples.Length Require Import PairedServices TruthFields TruthCallback TruthAllocated
  PairedSelection SelectionDispatch SelectionCounts SelectionAfter.

(* The generated caller tests the left operand once. On false it
   promotes the selected operand from the changed heap. On error
   neither argument is promoted and the exception stays pending. *)
Section SelectionAppend.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable pool : reserve_world.
  Variable p t base item : loc.
  Variable flags k l cap : Z.
  Variable syms : truth_symbols.
  Variable tables : table_kind -> loc.
  Variable nb : addr.
  Variable mp : option addr.
  Variable sq : addr.
  Variable how : connect.
  Variable same : bool.
  Local Notation y := (right_operand same 3%nat 4%nat).
  Local Notation q := (right_operand same p item).
  Local Notation z := (selected_identity how 3%nat y false).
  Local Notation selected_ptr := (selected_identity how p q false).
  Local Notation limit := (max_int ssize_t).
  Local Notation view := (truth_fields syms p t tables (test_targets nb mp sq)).
  Local Notation array := (truth_array token o c d thread interp cls mt pool p t base item flags k cap).
  Local Notation retained := (promoted_array token o c d thread interp cls mt pool p t base item flags k l cap selected_ptr).
  Local Notation core γ η := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation row γ η items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).
  Local Notation trace := (selected_run (sequence_model limit 5%nat) (append_question limit)
      [y;3%nat] (short_circuit how tt) before_method).

  Definition selected_after_test v :=
    (view ∗ ∃ γ η, list_roots γ [y;3%nat] ∗
      ((⌜v = val_of_loc selected_ptr ∧ trace 3 (Returned z) after_method⌝ ∗
        root γ z ∗ core γ η after_method None ∗ row γ η [4%nat;4%nat;3%nat] after_method ∗ retained) ∨
       (⌜v = val_of_loc NULL_loc ∧ trace 1 (Raised 5%nat) before_method⌝ ∗
         core γ η before_method (Some 5%nat) ∗ row γ η receiver_items before_method ∗
         array (Some 5%nat) ∗ low_count item l)))%I.

  Lemma borrow_operand γ η :
    core γ η before_method None ==∗ core γ η before_method None ∗ root γ y.
  Proof.
    iIntros "[Hg Hextra]". iDestruct "Hg" as (rs) "[Hs Hpending]".
    have Hy : live (objects before_method) y by apply check_live_exact; destruct same.
    iMod (root_acquire _ _ _ y Hy with "Hs") as "[Hs Hy]".
    iModIntro. iFrame "Hextra Hy". iExists _. by iFrame.
  Qed.

  Theorem wp_selection_append client api promote append env e :
    ordinary_pointer syms p -> feature flags (1 ≪ 25) = true -> 0 < k ≤ max_int u32 -> 0 < l ->
    select_entry how client api promote -∗ direct_entries syms nb api append -∗
    promote_code promote -∗ view -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    list_services token o c d e -∗ truth_initial token o c d thread interp cls mt pool p t base item flags k cap -∗
    low_count item l -∗ WP call_pair client p q {{ selected_after_test }}.
  Proof.
    iIntros (Hordinary Hflag Hk Hl) "Hclient Hapi Hpromote Hview Happ Hgrow Hrollback Hservices Hcells Hl".
    iPoseProof (append_truth_once token o c d thread interp cls mt pool p t base item flags k cap
      (tables SequenceTable) sq env e append Hflag Hk
      with "Happ Hgrow Hrollback Hservices Hcells") as "Happend".
    iMod bootstrap_method as (γ η) "(Hx & Hw & Hseq)".
    iMod (borrow_operand with "Hw") as "[Hw Hy]".
    iPoseProof (relay_direct (E := nat) p api) as "Hdirect".
    iPoseProof (wp_truth_from_graph_via syms p t tables nb mp sq _ Hordinary γ η IsTrue api
      api append with "Hdirect Hapi Hview Happend Hx Hw Hseq") as "H".
    iApply wp_fupd. iApply (wp_operands (Id := nat) with "Hclient").
    iApply (wp_wand with "H"). iIntros (v)
      "[Hfields [(%Hv & Hx & Hw & Hseq & Hsq & Harray)|(%Hv & Hx & Hw & Hseq & Hsq & Harray)]]".
    - iExists (Returned false). iSplit; first by iPureIntro; exact (proj2 Hv).
      iPoseProof (wp_promote_after_append token o c d thread interp cls mt pool p t base item
         flags k l cap promote selected_ptr (proj1 Hk) Hl (after_false_member how same p item)
         with "Hpromote Harray Hl") as "H".
      iApply (wp_wand with "H"). iIntros (u) "[-> Harr]".
      iAssert (list_roots γ [y;3%nat]) with "[Hy Hx]" as "Hroots".
      { rewrite /list_roots !big_sepL_cons big_sepL_nil. by iFrame. }
      iMod (retain_selected γ objects _ how 3%nat y false after_method
        with "Hw Hroots") as "(Hw & Hroots & Hz)".
      iModIntro. rewrite /selected_after_test split_truth_fields. iFrame "Hfields Hsq".
      iExists γ, η. iFrame "Hroots". iLeft. iFrame "Hz Hw Hseq Harr".
      iPureIntro. split; first done. apply short_circuit_exact.
      exists (Returned false). split; last done. apply append_question_exact. by left.
    - iExists (Raised 5%nat). iSplit; first by iPureIntro; exact (proj2 Hv).
      iModIntro. rewrite /selected_after_test split_truth_fields. iFrame "Hfields Hsq".
      iExists γ, η. iSplitL "Hy Hx".
      { rewrite /list_roots !big_sepL_cons big_sepL_nil. by iFrame. }
      iRight. iFrame "Hw Hseq Harray Hl". iPureIntro. split; first done.
      apply short_circuit_exact. exists (Raised 5%nat). split; last done.
      apply append_question_exact. by right.
  Qed.
End SelectionAppend.
