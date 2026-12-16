From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Mutation SequenceStorage Result
  Effects EffectTrace Length Truth Condition GuardedAppend GraphCollection GraphList GraphListEdit
  GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth FallibleAppend.
From SnakeEyes.Palladium Require Import Language TruthTest Select.
From SnakeEyes.Iris Require Import Contract Ownership Publication Condition.
From SnakeEyes.CAPI Require Import Unary Binary Truth Size.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSizeLoan
  SizeDispatch TruthCode TruthOps TruthDispatch ListCells NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListAppendApi ListAliasAppend.
From SnakeEyes.Examples.Length Require Import Code Proof PairedDispatch TruthFields
  TruthCallback TruthMapping AppendLength ConditionTrace SpareDispatch ResizeSlots ResizeTrace ResizeGraph
  Condition SpareChoice SelectionDispatch.
Local Open Scope Z_scope.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable rw : reserve_world.
  Local Notation state := (queue_state Id).
  Variable identify : state -> loc -> Id.
  Local Notation pool := (at_pool token γ η ptr outside resident o c d thread interp cls mt).
  Local Notation selected := (selected_error interp rw).
  Local Notation reserve := (λ actual err,
    (⌜actual = rw⌝ ∗ reserve_heap o c d thread interp cls mt actual err)%I).
  Local Notation active := (ResizeSlots.active token γ η ptr outside resident o c d
    thread interp cls mt rw identify).
  Local Notation fault := (ResizeSlots.failure interp rw identify).
  Local Notation loan := (logical_handle (root γ)).
  Variable effects : sequence_effects Id loc.
  Variable w : state.
  Variable x : Id.
  Variable h : sequence_header Id.
  Variable xs : list Id.
  Variable env : truth_symbols.
  Variable tables : table_kind -> loc.
  Local Notation p := (ptr x).
  Local Notation t := (ptr (sequence_class h)).
  Local Notation n := (Z.of_nat (length xs)).
  Local Notation fields := (metadata env t tables).
  Local Notation grown := (edit w x h (xs ++ [x])).
  Local Notation err := (identify w selected).
  Context {F : Type}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable enabled : state -> Id -> bool.
  Variable callback : F -> runtime_action state Id unit.
  Variable payload : Z -> runtime_action state Id Id.
  Variable exception : state -> Id -> Prop.
  Local Notation ask := (ResizeTrace.question cfg profile fault enabled).
  Local Notation dispatch := (ResizeTrace.model cfg profile fault callback payload exception).
  Hypothesis sub : subclass cfg w x h xs.
  Hypothesis ordinary : ordinary_pointer env p.
  Local Notation chosen how y := (pick how x y false).
  Local Notation traced how y := (operand_trace dispatch ask tt how x y w).

  (* Lend the left root to the test. Only after it returns successfully
     can a root be lent to Py_NewRef. Neither operand is promoted on
     error, and the caller regains its whole original frame. *)
  Theorem wp_choose how frame y client truth copy append appenv resize nb mp sq :
    enabled w x = true -> lends loan frame x x -> lends loan frame y y ->
    fntbl_entry client (operand_body how truth copy) -∗
    direct_entries env nb truth append -∗ list_append_code token o c d appenv resize append -∗
    promote_code copy -∗ fields (test_targets nb mp sq) -∗ frame -∗ active w None -∗
    WP call_pair client p (ptr y) {{ v,
      fields (test_targets nb mp sq) ∗ frame ∗
      ((⌜v = val_of_loc (ptr (chosen how y)) ∧
          traced how y 3%nat (Returned (chosen how y)) grown⌝ ∗
        root γ (chosen how y) ∗ active grown None) ∨
       (⌜v = val_of_loc NULL_loc ∧ traced how y 1%nat (Raised err) w⌝ ∗ active w (Some err))) }}.
  Proof.
    iIntros (Hyes Hl Hr) "Hfn Htruth Happend Hcopy Hfields Hframe Hw".
    iApply (select_body (E:=Id) with "Hfn").
    iDestruct (Hl with "Hframe") as "[[_ Hx] Hback]".
    iPoseProof (ResizeGraph.run_status token γ η ptr outside resident o c d thread interp cls mt
      rw identify effects w x h xs env tables cfg sub ordinary truth append appenv resize nb mp sq
      with "Htruth Happend Hfields Hx Hw") as "H".
    iApply (run_wand (truth_binding (Exception:=Id) IsTrue truth) with "H").
    iIntros (r) "(Hfields & Hx & Hresult)".
    iDestruct ("Hback" with "[Hx]") as "Hframe"; first by iFrame.
    iDestruct "Hresult" as "[[-> Hw]|[-> Hw]]".
    - iDestruct (Iris.Condition.selected loan how frame x x y y false Hl Hr
        with "Hframe") as "[[_ Hz] Hback]".
      iPoseProof (SpareChoice.wp_copy token γ η ptr outside resident reserve copy (chosen how y)
        (graph grown) None with "Hcopy Hz Hw") as "H".
      have Hptr : pick how p (ptr y) false = ptr (chosen how y) by destruct how.
      rewrite Hptr. iApply (wp_wand with "H"). iIntros (v) "(-> & Hz & Hnew & Hw)".
      iDestruct ("Hback" with "[Hz]") as "Hframe"; first by iFrame.
      iFrame "Hfields Hframe". iLeft. iSplit; last by iFrame.
      iPureIntro. split; first done.
      apply (selection_trace cfg profile fault enabled callback payload exception
        w x h xs sub how y _ _ _ Hyes). split; last done. by left.
    - iFrame "Hfields Hframe". iRight. iSplit; last done.
      iPureIntro. split; first done.
      apply (selection_trace cfg profile fault enabled callback payload exception
        w x h xs sub how y _ _ _ Hyes). split; last done. right. by exists err.
  Qed.

  Corollary wp_alias how client truth copy append appenv resize nb mp sq :
    enabled w x = true ->
    fntbl_entry client (operand_body how truth copy) -∗
    direct_entries env nb truth append -∗ list_append_code token o c d appenv resize append -∗
    promote_code copy -∗ fields (test_targets nb mp sq) -∗ root γ x -∗ active w None -∗
    WP call_pair client p p {{ v,
      fields (test_targets nb mp sq) ∗ root γ x ∗
      ((⌜v = val_of_loc p ∧ traced how x 3%nat (Returned x) grown⌝ ∗ root γ x ∗ active grown None) ∨
       (⌜v = val_of_loc NULL_loc ∧ traced how x 1%nat (Raised err) w⌝ ∗ active w (Some err))) }}.
  Proof.
    iIntros (Hyes) "Hfn Htruth Happend Hcopy Hfields Hx Hw".
    iPoseProof (wp_choose how (loan x x) x client truth copy append appenv resize nb mp sq Hyes
      (same loan x x) (same loan x x) with "Hfn Htruth Happend Hcopy Hfields [Hx] Hw") as "H";
      first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "(Hfields & [_ Hx] & Hresult)".
    iFrame "Hfields Hx". by destruct how.
  Qed.
End Clients.
