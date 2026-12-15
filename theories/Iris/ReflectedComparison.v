From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Attributes Result Calls Methods
  MethodComparison ReflectedComparison.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing GraphBootstrap Methods MethodGraph.

Lemma reverse_valid w : heap_closed (comparison_graph w).
Proof.
  have Hzero : is_class (comparison_graph w) 0 by exists (base_record w), [].
  have Hone : is_class (comparison_graph w) 1 by exists subclass_record, [0].
  have Hplain : record_valid (comparison_graph w) plain by apply initial_record_valid.
  have Hbase : live (comparison_graph w) (base_function w).
  { exists plain. rewrite /base_function. by destruct (events w). }
  intros x d Hx.
  have Hcases : d = base_record w \/ d = subclass_record \/ d = shadow \/ d = plain.
  { rewrite /object_at /comparison_graph !lookup_insert_Some lookup_gset_to_gmap_Some in Hx.
    naive_solver. }
  destruct Hcases as [->|[->|[->| ->]]]; last done.
  - change (record_valid (comparison_graph w) (put_attribute (initial_record 0 (ClassBases []))
      (comparison_name Less) (base_function w))).
    apply put_attribute_valid; first done. apply initial_record_valid; first done.
    intros y. by rewrite elem_of_nil.
  - change (record_valid (comparison_graph w) (put_attribute (initial_record 0 (ClassBases [0]))
      (comparison_name Greater) 6)).
    apply put_attribute_valid; first by exists plain. apply initial_record_valid; first done.
    intros y. rewrite elem_of_cons elem_of_nil. by intros [->|[]].
  - change (record_valid (comparison_graph w) (put_attribute (initial_record 1 Ordinary)
      (comparison_name Greater) 4)).
    apply put_attribute_valid; first by exists plain. by apply initial_record_valid.
Qed.

Definition operand_roots : gmultiset nat := {[+ 2 +]} ⊎ {[+ 3 +]}.

Lemma operands_live w : rooted (comparison_graph w) operand_roots.
Proof.
  intros x. rewrite /operand_roots gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [->| ->]; [by exists plain|by exists shadow].
Qed.

Lemma replacement_graph mode :
  <[0 := Some (put_attribute (base_record (initial_reverse mode)) (comparison_name Less) 5)]>
    (comparison_graph (initial_reverse mode)) = comparison_graph (first_world mode).
Proof.
  rewrite /comparison_graph insert_insert_eq /base_record /put_attribute /=.
  by destruct mode.
Qed.

(* If descriptor preparation fails, the dispatcher holds the descriptor
   during the getter. In the other cases it holds a direct method target. *)
Definition reverse_target mode := Target 6 (match mode with GetterFails => None | _ => Some 3 end).
Definition comparison_roots (rs : gmultiset nat) mode :=
  match mode with BodyFails => rs | _ => rs ⊎ {[+ 8 +]} end.


Section Reflected.
  Context `{!objectsG Σ nat}.
  Implicit Types (γ : object_names) (rs : gmultiset nat).

  Lemma reflected_mutate γ rs mode :
    tracing_state γ (comparison_graph (initial_reverse mode)) rs ==∗
    tracing_state γ (comparison_graph (first_world mode)) rs ∗
    ⌜lookup_comparison reverse_methods reverse_protocol Less (first_world mode) 2 =
       ComparisonDescriptor 5⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_capture _ _ _ (reverse_target mode) with "Hs") as "[Hs Ht]".
    { split; first by exists plain. destruct mode; [by exists shadow|by exists shadow|done]. }
    iMod (traced_put_attribute _ _ _ 0 (base_record (initial_reverse mode))
      (comparison_name Less) 5 with "Hs") as "Hs"; [done|by exists plain|].
    iEval (rewrite replacement_graph) in "Hs".
    iSplitL; last by iPureIntro; destruct (reverse_lookup mode) as (_ & _ & _ & _ & ->).
    destruct mode.
    - iMod (traced_return _ _ _ _ 7 with "Hs Ht") as "[Hs Hv]"; first by exists plain.
      iApply (traced_drop with "Hs Hv").
    - iApply (traced_release with "Hs Ht").
    - iMod (traced_release with "Hs Ht") as "[Hs Hfacts]".
      iMod (root_acquire _ _ _ 7 with "Hs") as "[Hs Hv]"; first by exists plain.
      iApply (traced_drop with "[$Hs $Hfacts] Hv").
  Qed.

  Lemma reflected_replacement γ rs mode f :
    lookup_comparison reverse_methods reverse_protocol Less (first_world mode) 2 =
      ComparisonDescriptor f ->
    first_answer mode = Returned None ->
    tracing_state γ (comparison_graph (first_world mode)) rs ==∗
    tracing_state γ (comparison_graph (object_world mode)) (rs ⊎ {[+ 8 +]}) ∗ root γ 8.
  Proof.
    iIntros (Hlookup Hdeclined) "Hs".
    destruct (reverse_lookup mode) as (_ & _ & _ & _ & Hfound).
    rewrite Hfound in Hlookup. injection Hlookup as <-.
    iMod (traced_capture _ _ _ (Target 5 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; by exists plain. }
    have Hgraph : comparison_graph (object_world mode) = comparison_graph (first_world mode)
      by destruct mode; try discriminate.
    rewrite Hgraph. iApply (traced_return with "Hs Ht"). by exists plain.
  Qed.

  Lemma reflected_object γ rs mode :
    tracing_state γ (comparison_graph (initial_reverse mode)) rs ==∗
    tracing_state γ (comparison_graph (object_world mode)) (comparison_roots rs mode) ∗
    success_refs (root γ) (object_answer mode) ∗
    ⌜compare_call reverse_model Less 2 3 (initial_reverse mode)
      (object_answer mode) (object_world mode)⌝.
  Proof.
    iIntros "Hs". iMod (reflected_mutate _ _ mode with "Hs") as "[Hs %Hlookup]".
    iAssert (⌜compare_call reverse_model Less 2 3 (initial_reverse mode)
      (object_answer mode) (object_world mode)⌝)%I as "$"; first by iPureIntro; apply reverse_comparison.
    destruct mode; [|by iFrame|];
      iApply (reflected_replacement _ _ _ _ Hlookup (eq_refl _) with "Hs").
  Qed.

  Example reflected_boolean mode :
    ⊢ |==> ∃ γ, tracing_state γ (comparison_graph (boolean_world mode)) operand_roots ∗
      root γ 2 ∗ root γ 3 ∗
      ⌜compare_bool reverse_model Less 2 3 (initial_reverse mode)
        (boolean_answer mode) (boolean_world mode)⌝.
  Proof.
    iMod (bootstrap_graph _ _ (reverse_valid (initial_reverse mode)) (operands_live _)) as
      (γ) "(Hs & _ & Hroots)".
    iEval (rewrite /operand_roots big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iMod (reflected_object _ _ mode with "Hs") as "(Hs & Hresult & _)".
    iExists γ. iDestruct "Hroots" as "[$ $]".
    iSplitL; last by iPureIntro; apply reverse_boolean.
    destruct mode; [|done|]; iApply (traced_drop with "Hs Hresult").
  Qed.
End Reflected.
