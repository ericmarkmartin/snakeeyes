From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Mutation SequenceStorage Result
  Effects EffectTrace Length Truth Condition GuardedAppend GraphCollection GraphList GraphListEdit
  GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth.
From SnakeEyes.Palladium Require Import Language TruthTest Select.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Truth.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSizeLoan
  SizeDispatch TruthCode TruthOps TruthDispatch ListCells ListAppend ListSlots ListSelfAppend.
From SnakeEyes.Examples.Length Require Import Code Proof PairedDispatch TruthFields
  TruthCallback TruthMapping AppendLength ConditionTrace SpareDispatch.
Local Open Scope Z_scope.

Local Notation maximum := (max_int ssize_t).
Section Trace.
  Context `{Countable Id} {F : Type}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Local Notation state := (queue_state Id).
  Variable enabled : state -> Id -> bool.
  Variable callback : F -> runtime_action state Id unit.
  Variable payload : Z -> runtime_action state Id Id.
  Variable exception : state -> Id -> Prop.
  Local Notation sq := (AppendLength.callbacks cfg profile maximum report_seven).
  Local Notation mp := (AppendLength.mapping cfg maximum).
  Local Notation valid := SignedScript.available.
  Local Notation slots := (AppendTruth.slots cfg profile maximum report_seven enabled).
  Local Notation test := (GraphTruth.predicate (AppendTruth.predicate cfg profile)).
  Local Notation measure := (GraphTruth.measure cfg maximum sq valid mp).
  Local Notation lookup := (GraphSize.lookup cfg maximum sq valid ObjectSize).
  Local Notation invoke := (GraphSize.invoke cfg maximum sq mp).

  Definition model := RuntimeModel maximum lookup (unavailable cfg ObjectSize)
    invoke callback payload exception.
  Definition question := ask_truth slots test measure.

  Variable w : state.
  Variable x : Id.
  Variable h : sequence_header Id.
  Variable xs : list Id.
  Hypothesis row : subclass cfg w x h xs.
  Local Notation n := (Z.of_nat (length xs)).
  Local Notation grown := (edit w x h (xs ++ [x])).
  Local Notation traced := (guard_trace model question x w 2%nat).

  Hypothesis admitted : admit_size profile w x (S (length xs)) = true.

  Lemma answered :
    enabled w x = true ->
    effect_at (question tt x) w (Returned false) grown.
  Proof.
    intros Hyes.
    have Hask := by_append cfg profile maximum report_seven enabled w x h xs row Hyes.
    by rewrite admitted in Hask.
  Qed.

  Lemma via_predicate :
    enabled w x = true -> traced (Returned 0) grown.
  Proof.
    intros Hyes. have Htest := answered Hyes.
    have Hrun := false_branch cfg profile maximum report_seven enabled w x h xs row Hyes admitted.
    by apply (guard_exact model question x w _ _ _ _ _ _ _ Htest Hrun).
  Qed.

  Lemma via_mapping :
    enabled w x = false -> 0 < n <= maximum -> traced (Returned 7) grown.
  Proof.
    intros Hno Hbound.
    have Htest := by_storage cfg profile maximum report_seven enabled w x h xs row Hno
      (proj2 Hbound).
    have Hnz : negb (Nat.eqb (length xs) 0) = true by destruct (length xs); [lia|done].
    rewrite Hnz in Htest.
    have Hrun := inherited_nonempty cfg profile maximum report_seven enabled w x h xs
      row Hno Hbound.
    rewrite admitted in Hrun. by apply (guard_exact model question x w _ _ _ _ _ _ _ Htest Hrun).
  Qed.

  Lemma empty :
    enabled w x = false -> xs = [] -> traced (Returned 0) w.
  Proof.
    intros Hno Hempty. have Hz : subclass cfg w x h [] by rewrite -Hempty.
    have Htest := by_storage cfg profile maximum report_seven enabled w x h [] Hz Hno
      ltac:(done).
    have Hrun := inherited_empty cfg profile maximum report_seven enabled w x h Hz Hno.
    by apply (guard_exact model question x w _ _ _ _ _ _ _ Htest Hrun).
  Qed.
End Trace.

Section Execution.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Context {F : Type}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Local Notation state := (queue_state Id).
  Variable enabled : state -> Id -> bool.
  Variable callback : F -> runtime_action state Id unit.
  Variable payload : Z -> runtime_action state Id Id.
  Variable exception : state -> Id -> Prop.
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
  Local Notation active w := (runtime (graph w) None).
  Local Notation did_append :=
    (append_call (storage_arrays effects) x xs (graph w) x (Returned tt) (graph grown)).
  Local Notation ask := (question cfg profile enabled).
  Local Notation dispatch := (model cfg profile callback payload exception).
  Hypothesis sub : subclass cfg w x h xs.
  Hypothesis ordinary : ordinary_pointer env p.
  Hypothesis admitted : admit_size profile w x (S (length xs)) = true.
  Hypothesis spare : forall base cap,
    list_slots token base (ptr <$> xs) cap -∗ ⌜n < cap⌝.

  Local Notation traced := (guard_trace dispatch ask x w 2%nat).
  Local Notation path := (ThroughSequence t (tables SequenceTable)).

  (* The guard obtains its true result from the physical mapping
     length. The concrete row itself provides the range proof. *)
  Theorem wp_inherited client truth size helpers senv append appenv mp sq :
    enabled w x = false -> xs <> [] ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    mapping_entries env mp truth helpers -∗ route_code path senv size -∗
    fntbl_entry (fn_loc sq) (impl_client_append_box_length append) -∗
    append_entries appenv append -∗ fields (mapping_targets mp (Some sq)) -∗
    root γ x -∗ active w -∗ WP call_ptr client p {{ v,
      ⌜val_to_Z v ssize_t = Some 7 ∧ did_append ∧ traced (Returned 7) grown⌝ ∗
      fields (mapping_targets mp (Some sq)) ∗ root γ x ∗ active grown }}.
  Proof.
    iIntros (Hno Hnonempty) "Hclient Htruth Hsize Hfn Happend Hfields Hx Hw".
    iAssert ⌜0 < n <= maximum⌝%I as %Hrange.
    { iDestruct (borrow_length token γ η ptr outside resident reserve (graph w) x h xs None
        (proj1 sub) with "Hw") as "[%Hfit _]".
      iPureIntro. split; last by apply Hfit. by destruct xs; [done|simpl; lia]. }
    iPoseProof (inherited_guard token γ η ptr outside resident reserve effects
      (graph w) x h xs env tables (proj1 sub) ordinary spare client truth size
      helpers senv append appenv mp sq Hnonempty
      with "Hclient Htruth Hsize Hfn Happend Hfields Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & %Hdone & Hfields & Hw)".
    iFrame. iPureIntro. split; first done. split; first done.
    exact (via_mapping cfg profile enabled callback payload exception w x h xs
      sub admitted Hno Hrange).
  Qed.

  Theorem wp_installed client truth size append appenv nb mp sq :
    enabled w x = true ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    direct_entries env nb truth append -∗ append_entries appenv append -∗
    fields (test_targets nb mp sq) -∗ root γ x -∗ active w -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v ssize_t = Some 0 ∧ did_append ∧ traced (Returned 0) grown⌝ ∗
      fields (test_targets nb mp sq) ∗ root γ x ∗ active grown }}.
  Proof.
    iIntros (Hyes) "Hclient Htruth Happend Hfields Hx Hw".
    iPoseProof (status_guard token γ η ptr outside resident reserve effects
      (graph w) x h xs env tables (proj1 sub) ordinary spare client truth size
      append appenv nb mp sq with "Hclient Htruth Happend Hfields Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & %Hdone & Hfields & Hw)".
    iFrame. iPureIntro. split; first done. split; first done.
    exact (via_predicate cfg profile enabled callback payload exception w x h xs
      sub admitted Hyes).
  Qed.

  Theorem wp_empty client truth size helpers mp sq :
    enabled w x = false -> xs = [] ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    mapping_entries env mp truth helpers -∗ fields (mapping_targets mp sq) -∗
    root γ x -∗ active w -∗ WP call_ptr client p {{ v,
      ⌜val_to_Z v ssize_t = Some 0 ∧ traced (Returned 0) w⌝ ∗
      fields (mapping_targets mp sq) ∗ root γ x ∗ active w }}.
  Proof.
    iIntros (Hno Hempty) "Hclient Htruth Hfields Hx Hw".
    iPoseProof (empty_guard token γ η ptr outside resident reserve
      (graph w) x h xs env tables (proj1 sub) ordinary client truth size
      helpers mp sq Hempty with "Hclient Htruth Hfields Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hfields & Hw)".
    iFrame. iPureIntro. split; first done.
    exact (empty cfg profile enabled callback payload exception w x h xs sub Hno Hempty).
  Qed.
End Execution.
