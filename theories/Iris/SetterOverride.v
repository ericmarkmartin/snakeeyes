From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes Tracing Result Mutation Methods
  AttributeWrite SetterOverride.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing TracingUpdates GraphBootstrap
  Methods MethodGraph DescriptorWrite.

Lemma writer_closed phase : heap_closed (setter_graph phase).
Proof.
  have Hmeta : is_class (setter_graph phase) 1 by exists setter_meta, []; destruct phase.
  have Hdesc : is_class (setter_graph phase) 3 by exists descriptor_class, []; destruct phase.
  have Hnamed : is_class (setter_graph phase) 12 by exists named_class, []; destruct phase.
  have Hmanaged : is_class (setter_graph phase) 0 by exists (managed_type phase), []; destruct phase.
  have Hclass : record_valid (setter_graph phase) setter_meta.
  { apply initial_record_valid; first done. intros y. by rewrite elem_of_nil. }
  intros x d Hx.
  have Hrecord : d = managed_type phase \/ d = setter_meta \/ d = writer_obj 0 \/
      d = descriptor_class \/ d = writer_obj 3 \/ d = named_class \/
      d = writer_obj 12 \/ d = writer_obj 1.
  { destruct phase; rewrite /object_at /setter_graph /setter_base !lookup_insert_Some
      lookup_gset_to_gmap_Some in Hx;
      repeat match type of Hx with
      | _ \/ _ => destruct Hx as [Hx|Hx]
      | _ /\ _ => destruct Hx as [_ Hx]
      end; try discriminate; injection Hx as <-;
      repeat first [by left | right | reflexivity]. }
  destruct Hrecord as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]].
  - apply put_attribute_valid; last done. by exists (writer_obj 3); destruct phase.
  - done.
  - by apply initial_record_valid.
  - apply put_attribute_valid; first by exists (writer_obj 1); destruct phase.
    apply put_attribute_valid; first by exists (writer_obj 1); destruct phase. done.
  - by apply initial_record_valid.
  - apply put_attribute_valid; first by exists (writer_obj 1); destruct phase.
    apply put_attribute_valid; first by exists (writer_obj 1); destruct phase. done.
  - by apply initial_record_valid.
  - by apply initial_record_valid.
Qed.

(* The receiver is also the assigned value. Key 9 and its canonical
   spelling 10 have equal text and distinct identities. *)
Definition writer_roots : gmultiset nat :=
  {[+ 2 +]} ⊎ {[+ 9 +]} ⊎ {[+ 2 +]} ⊎ {[+ 5 +]} ⊎ {[+ 10 +]} ⊎ {[+ 11 +]}.

Lemma writer_rooted : rooted (setter_graph InitialSetter) writer_roots.
Proof.
  intros x. rewrite /writer_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[[[[->| ->]| ->]| ->]| ->]| ->]; [by exists (writer_obj 0)|by exists (writer_obj 1)|
    by exists (writer_obj 0)|by exists (writer_obj 3)|by exists (writer_obj 1)|by exists (writer_obj 1)].
Qed.

Definition writer_swapped :=
  <[0 := Some (put_attribute (managed_type InitialSetter) writer_key 5)]>
    (setter_graph InitialSetter).

Lemma setter_allocation : <[8 := Some (writer_obj 1)]> writer_swapped = setter_graph SetterResult.
Proof.
  rewrite /writer_swapped /setter_graph /setter_base insert_insert_eq /managed_type
    /put_attribute /= insert_insert_eq. done.
Qed.

Lemma result_retirement : <[8 := None]> (setter_graph SetterResult) = setter_graph ResultReleased.
Proof. by rewrite /setter_graph insert_insert_eq. Qed.

Lemma descriptor_retirement :
  <[4 := None]> (setter_graph ResultReleased) = setter_graph SetterReleased.
Proof.
  rewrite /setter_graph /setter_base (insert_insert_ne _ 4 8) // (insert_insert_ne _ 4 0) //
    (insert_insert_ne _ 4 1) // (insert_insert_ne _ 4 2) // (insert_insert_ne _ 4 3) //
    insert_insert_eq.
Qed.

Section Setter.
  Context `{!objectsG Σ nat}.
  Implicit Types (γ : object_names) (rs : gmultiset nat).
  Local Notation before := (setter_graph InitialSetter).
  Local Notation temporary := (setter_graph SetterResult).
  Local Notation changed := (setter_graph ResultReleased).
  Local Notation final := (setter_graph SetterReleased).

  Lemma capture_managed γ rs w d :
    selected_writer changing_writer 2 10 w = Some d ->
    tracing_state γ (setter_graph (write_stage w)) rs ==∗
      tracing_state γ (setter_graph (write_stage w)) (rs ⊎ {[+ d +]}) ∗ root γ d.
  Proof.
    iIntros (Hchoice) "[Hs Hfacts]".
    iMod (capture_writer_graph changing_writer γ 2 10 w rs with "Hs") as "H".
    iEval (rewrite Hchoice) in "H". iDestruct "H" as "[Hs Hd]". by iFrame.
  Qed.

  Lemma traced_setter_call γ rs :
    tracing_state γ before rs ==∗
      tracing_state γ temporary (rs ⊎ {[+ 10 +]} ⊎ {[+ 4 +]} ⊎ {[+ 8 +]}) ∗
      root γ 10 ∗ root γ 4 ∗ root γ 8.
  Proof.
    iIntros "Hs".
    iMod (traced_root _ _ _ 10 with "Hs") as "[Hs Hkey]"; first by exists (writer_obj 1).
    iMod (capture_managed γ _ (normalized_write initial_setter 9) 4 (eq_refl _)
      with "Hs") as "[Hs Hd]".
    iMod (traced_capture _ _ _ (Target 6 (Some 4)) with "Hs") as "[Hs Ht]".
    { split; [by exists (writer_obj 1)|by exists (writer_obj 3)]. }
    iMod (traced_put_attribute _ _ _ 0 (managed_type InitialSetter) writer_key 5 with "Hs")
      as "Hs"; [done|by exists (writer_obj 3)|].
    iMod (traced_allocate γ writer_swapped _ 8 (writer_obj 1) with "Hs") as "Hs"; first done.
    { rewrite setter_allocation. apply (writer_closed SetterResult 8). done. }
    iEval (rewrite setter_allocation) in "Hs".
    iMod (traced_return _ _ _ _ 8 with "Hs Ht") as "[Hs Hr]"; first by exists (writer_obj 1).
    by iFrame.
  Qed.

  (* Releasing the returned temporary can observe the replacement.
     The old descriptor remains rooted throughout that cleanup. *)
  Lemma traced_assignment γ rs :
    4 ∉ rs -> 8 ∉ rs -> tracing_state γ before rs ==∗
      tracing_state γ final rs ∗ retired γ 8 ∗ retired γ 4 ∗
      ⌜run_change 2 9 (Some 2) initial_setter (Returned tt) setter_complete⌝.
  Proof.
    iIntros (H4 H8) "Hs".
    iMod (traced_setter_call with "Hs") as "(Hs & Hkey & Hd & Hresult)".
    iMod (traced_last γ temporary _ 8 (writer_obj 1) (eq_refl _)
      with "Hs Hresult") as "[Hs Hr]".
    { rewrite !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. naive_solver. }
    { rewrite result_retirement. apply writer_closed. }
    iEval (rewrite result_retirement) in "Hs".
    iMod (traced_last γ changed _ 4 (writer_obj 3) (eq_refl _) with "Hs Hd") as "[Hs Hd]".
    { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. naive_solver. }
    { rewrite descriptor_retirement. apply writer_closed. }
    iEval (rewrite descriptor_retirement) in "Hs".
    iMod (traced_drop with "Hs Hkey") as "Hs". iFrame. iPureIntro. by apply assignment_complete.
  Qed.

  Lemma traced_deletion γ rs :
    tracing_state γ final rs ==∗
      tracing_state γ final (rs ⊎ {[+ 11 +]}) ∗ root γ 11 ∗
      ⌜run_change 2 9 None setter_complete (Raised tt) deletion_complete⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_root _ _ _ 10 with "Hs") as "[Hs Hkey]"; first by exists (writer_obj 1).
    iMod (capture_managed γ _ (normalized_write setter_complete 9) 5 (eq_refl _)
      with "Hs") as "[Hs Hd]".
    iMod (traced_capture _ _ _ (Target 7 (Some 5)) with "Hs") as "[Hs Ht]".
    { split; [by exists (writer_obj 1)|by exists (writer_obj 3)]. }
    (* Keep the exception rooted while releasing descriptor and name. *)
    iMod (traced_return _ _ _ _ 11 with "Hs Ht") as "[Hs He]"; first by exists (writer_obj 1).
    have Horder : rs ⊎ {[+ 10 +]} ⊎ {[+ 5 +]} ⊎ {[+ 11 +]} =
        rs ⊎ {[+ 11 +]} ⊎ {[+ 10 +]} ⊎ {[+ 5 +]}.
    { apply gmultiset_eq. intros x. rewrite !multiplicity_disj_union. lia. }
    iEval (rewrite Horder) in "Hs".
    iMod (traced_drop with "Hs Hd") as "Hs".
    iMod (traced_drop with "Hs Hkey") as "Hs". iFrame. iPureIntro. by apply deletion_complete_error.
  Qed.

  Lemma traced_aliased_name γ rs k :
    live before (canonical_key k) ->
    tracing_state γ before rs ==∗ tracing_state γ before rs ∗
      ⌜run_change 13 k (Some 13) initial_setter (Returned tt) (name_complete k 14 [13])⌝.
  Proof.
    iIntros (Hlive) "Hs".
    iMod (traced_root _ _ _ _ Hlive with "Hs") as "[Hs Hkey]".
    iMod (traced_capture _ _ _ (Target 14 (Some 13)) with "Hs") as "[Hs Ht]".
    { split; [by exists (writer_obj 1)|by exists (writer_obj 12)]. }
    iMod (traced_return _ _ _ _ _ Hlive with "Hs Ht") as "[Hs Hr]".
    iMod (traced_drop with "Hs Hr") as "Hs".
    iMod (traced_drop with "Hs Hkey") as "Hs". iFrame. iPureIntro. by apply named_assignment.
  Qed.

  Example replacement_then_failure :
    ⊢ |==> ∃ γ, tracing_state γ final (writer_roots ⊎ {[+ 11 +]}) ∗
      retired γ 8 ∗ retired γ 4 ∗ root γ 2 ∗ root γ 9 ∗ root γ 2 ∗
      root γ 5 ∗ root γ 10 ∗ root γ 11 ∗ root γ 11 ∗
      ⌜run_change 2 9 (Some 2) initial_setter (Returned tt) setter_complete ∧
        run_change 2 9 None setter_complete (Raised tt) deletion_complete⌝.
  Proof.
    iMod (bootstrap_graph _ _ (writer_closed InitialSetter) writer_rooted)
      as (γ) "(Hs & _ & Hroots)".
    iMod (traced_assignment with "Hs") as "(Hs & Hr & Hd & %Hset)".
    { rewrite /writer_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
      naive_solver. }
    { rewrite /writer_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
      naive_solver. }
    iMod (traced_deletion with "Hs") as "(Hs & He & %Hdelete)".
    iEval (rewrite /writer_roots !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[[[[H2 H9] Hv] H5] H10] H11]". iExists γ. by iFrame.
  Qed.
End Setter.
