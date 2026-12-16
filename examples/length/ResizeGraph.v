From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Mutation SequenceStorage Result
  Effects EffectTrace Length Truth Condition GuardedAppend GraphCollection GraphList GraphListEdit
  GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth FallibleAppend.
From SnakeEyes.Palladium Require Import Language TruthTest Select.
From SnakeEyes.Iris Require Import Contract Ownership Effects AppendLength FallibleAppend.
From SnakeEyes.CAPI Require Import Unary Binary Truth Size.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSizeLoan
  SizeDispatch TruthCode TruthOps TruthDispatch ListCells NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListAppendApi ListAliasAppend.
From SnakeEyes.Examples.Length Require Import Code Proof PairedDispatch TruthFields
  TruthCallback TruthMapping AppendLength ConditionTrace SpareDispatch ResizeSlots ResizeTrace.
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
  Local Notation loan := (λ p x, (⌜p = ptr x⌝ ∗ root γ x)%I).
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
  Local Notation borrow := (borrow_length token γ η ptr outside resident reserve
    (graph w) x h xs None).
  Local Lemma pointer_eq a y : loan a y -∗ ⌜a = ptr y⌝.
  Proof. by iIntros "[$ _]". Qed.
  Local Notation implementation := (append_contract token γ η ptr outside resident
    o c d thread interp cls mt rw identify loan pointer_eq effects).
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
  Local Notation traced := (guard_trace dispatch ask x w).
  Local Notation path := (ThroughSequence t (tables SequenceTable)).

  (* The switching class and slot fields survive the callback. The
     writable list header is returned to the runtime before reentry. *)
  Lemma run_status api append appenv resize nb mp sq :
    direct_entries env nb api append -∗ list_append_code token o c d appenv resize append -∗
    fields (test_targets nb mp sq) -∗ root γ x -∗ active w None -∗
    run (truth_binding (Exception:=Id) IsTrue api) p (λ r,
      fields (test_targets nb mp sq) ∗ root γ x ∗
      ((⌜r = Returned false⌝ ∗ active grown None) ∨
       (⌜r = Raised err⌝ ∗ active w (Some err))))%I.
  Proof.
    iIntros "(Hapi & Htype & Hfn) Happend Hfields Hx Hw".
    iDestruct (borrow (proj1 sub) with "Hw") as "(_ & Hobj & Hn & Hclose)".
    iApply (wp_truth_direct env p t tables (test_targets nb mp sq) api emp
      with "Hapi Htype [$Hobj $Hfields] [] [Hn Hclose Hfn Happend Hx]"); first done.
    iIntros "[Hobj Hfields] _". rewrite (select_test env p nb mp sq ordinary) /follow.
    iPoseProof ("Hclose" with "Hobj Hn") as "Hw".
    iPoseProof (implementation _ _ _ with "Happend") as "#Hself".
    iPoseProof (ResizeSlots.truth_slot with "Hfn Hself") as "#Hslot".
    iPoseProof (FallibleAppend.call_at active loan fault false _ p x w h xs (proj1 sub)
      with "Hslot [$Hx] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv after Hrun) "[[_ Hx] Hw]".
    iExists r. iFrame "Hfields Hx". iSplit; first done.
    destruct Hrun as [[-> ->]|(ex & -> & He & ->)].
    - iLeft. by iSplit.
    - unfold ResizeSlots.failure in He. subst ex. iRight. by iSplit.
  Qed.

  (* Read the same generated guard as the spare-capacity specialization.
     Failure in the truth method propagates without calling Size. *)
  Lemma wp_status client truth size append appenv resize nb mp sq :
    enabled w x = true ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    direct_entries env nb truth append -∗ list_append_code token o c d appenv resize append -∗
    fields (test_targets nb mp sq) -∗ root γ x -∗ active w None -∗
    WP call_ptr client p {{ v,
      fields (test_targets nb mp sq) ∗ root γ x ∗
      ((⌜val_to_Z v ssize_t = Some 0 ∧ traced 2%nat (Returned 0) grown⌝ ∗ active grown None) ∨
       (⌜val_to_Z v ssize_t = Some (-1) ∧ traced 1%nat (Raised err) w⌝ ∗ active w (Some err))) }}.
  Proof.
    iIntros (Hb) "Hclient Htruth Happend Hfields Hx Hw".
    iPoseProof (run_status with "Htruth Happend Hfields Hx Hw") as "H".
    iApply (wp_client_guarded_length with "Hclient").
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "(Hfields & Hx & [[-> Hw]|[-> Hw]])".
    - iExists 0. iSplit; first done. iLeft. iSplit; first by iLeft.
      iIntros (u Hu). iFrame "Hfields Hx". iLeft. iFrame "Hw".
      iPureIntro. split; first done.
      apply (status_trace cfg profile fault enabled callback payload exception w x h xs sub _ _ _ Hb).
      split; last done. by left.
    - iExists (-1). iSplit; first done. iLeft. iSplit; first by iRight.
      iIntros (u Hu). iFrame "Hfields Hx". iRight. iFrame "Hw".
      iPureIntro. split; first done.
      apply (status_trace cfg profile fault enabled callback payload exception w x h xs sub _ _ _ Hb).
      split; last done. right. by exists err.
  Qed.

  (* The inherited mapping observes the old count. A positive count
     leads to the sequence method, which now executes the full append
     path including memory service dispatch and reserve rollback. *)
  Lemma wp_inherited client truth size helpers senv append appenv resize mp sq :
    enabled w x = false -> xs <> [] ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    mapping_entries env mp truth helpers -∗ route_code path senv size -∗
    fntbl_entry (fn_loc sq) (impl_client_append_box_length append) -∗
    list_append_code token o c d appenv resize append -∗ fields (mapping_targets mp (Some sq)) -∗
    root γ x -∗ active w None -∗ WP call_ptr client p {{ v,
      fields (mapping_targets mp (Some sq)) ∗ root γ x ∗
      ((⌜val_to_Z v ssize_t = Some 7 ∧ traced 2%nat (Returned 7) grown⌝ ∗ active grown None) ∨
       (⌜val_to_Z v ssize_t = Some (-1) ∧ traced 2%nat (Raised err) w⌝ ∗ active w (Some err))) }}.
  Proof.
    iIntros (Hb Hne) "Hclient Htruth Hsize Hfn Happend Hfields Hx Hw".
    iDestruct (borrow (proj1 sub) with "Hw") as "(%Hbound & Hobj & Hn & Hclose)".
    iApply (wp_guard_from_count env p t tables mp (Some sq) ordinary
      client truth size helpers n _ Hbound with "Hclient Htruth [$Hobj $Hfields] Hn").
    iIntros "Hfields Hn".
    have Hfit : 0 < n <= max_int ssize_t.
    { split; last by apply Hbound. destruct xs; [done|simpl; lia]. }
    have Hpositive : Z.eqb n 0 = false by apply Z.eqb_neq; lia.
    rewrite Hpositive.
    iEval (rewrite (split_sequence_target env p t tables _ sq eq_refl)) in "Hfields".
    iDestruct "Hfields" as "[Hview Hother]".
    iApply (wp_routed_size path senv size p sq with "Hsize Hview").
    iIntros "[Hobj Hseq]".
    iPoseProof ("Hclose" with "Hobj Hn") as "Hw".
    iPoseProof (implementation _ _ _ with "Happend") as "#Hself".
    iPoseProof (ResizeSlots.length_slot with "Hfn Hself") as "#Hslot".
    iPoseProof (FallibleAppend.call_at active loan fault report_seven _ p x w h xs (proj1 sub)
      with "Hslot [$Hx] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv after Hrun) "[[_ Hx] Hw]".
    iSplit; first by iPureIntro; exists (length_number r).
    iDestruct "Hother" as "(Hnb & Hmp & Hsingle)".
    iSplitL "Hnb Hmp Hseq Hsingle"; first by iFrame.
    iFrame "Hx". destruct Hrun as [[-> ->]|(ex & -> & He & ->)].
    - iLeft. iSplit; last done. iPureIntro. split; first done.
      apply (mapping_trace cfg profile fault enabled callback payload exception w x h xs sub _ _ _ Hb Hfit).
      split; last done. by left.
    - unfold ResizeSlots.failure in He. subst ex. iRight. iSplit; last done.
      iPureIntro. split; first done.
      apply (mapping_trace cfg profile fault enabled callback payload exception w x h xs sub _ _ _ Hb Hfit).
      split; last done. right. by exists err.
  Qed.
End Clients.
