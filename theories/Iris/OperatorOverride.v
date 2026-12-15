From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Attributes Methods Operators Calls MethodComparison MethodArithmetic
  MethodOverload OperatorOverride.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing GraphBootstrap Attributes Methods MethodGraph.

Lemma override_valid w : heap_closed (override_graph w).
Proof.
  have Hmeta : is_class (override_graph w) 14
    by exists (initial_record 14 (ClassBases [])), [].
  have Hbase : is_class (override_graph w) 0 by exists base_type, [].
  have Hderived : is_class (override_graph w) 1 by exists (derived_type w), [0].
  have Hdescriptor : is_class (override_graph w) 2 by exists descriptor_type, [].
  have Hempty : record_valid (override_graph w) (initial_record 14 (ClassBases [])).
  { apply initial_record_valid; first done. intros y. by rewrite elem_of_nil. }
  intros x d Hx.
  rewrite /object_at /override_graph !lookup_insert_Some lookup_gset_to_gmap_Some in Hx.
  repeat (destruct Hx as [[_ Hrec]|[_ Hx]]; first injection Hrec as <-).
  - change (record_valid (override_graph w) (put_attribute (put_attribute
      (initial_record 14 (ClassBases [])) reverse_add 5) forward_add 9)).
    apply put_attribute_valid; first by exists (operand 14).
    apply put_attribute_valid; first by exists (operand 2). done.
  - change (record_valid (override_graph w) (put_attribute
      (initial_record 14 (ClassBases [0])) reverse_add (if replaced w then 8 else 6))).
    apply put_attribute_valid.
    + destruct (replaced w); [by exists (operand 14)|by exists (operand 2)].
    + apply initial_record_valid; first done. intros y. rewrite elem_of_cons elem_of_nil.
      by intros [->|[]].
  - change (record_valid (override_graph w) (put_attribute
      (initial_record 14 (ClassBases [])) (comparison_name Calls.Unequal) 7)).
    apply put_attribute_valid; first by exists (operand 14). done.
  - by apply initial_record_valid.
  - by apply initial_record_valid.
  - by apply initial_record_valid.
  - by apply initial_record_valid.
  - done.
  - destruct Hx as [_ Heq]. injection Heq as <-. by apply initial_record_valid.
Qed.

Lemma updated_override :
  <[1 := Some (put_attribute (derived_type initial_override) reverse_add 8)]>
    (override_graph initial_override) = override_graph checked.
Proof.
  rewrite /override_graph insert_insert_ne // insert_insert_eq.
Qed.

(* The two operands and the callback's references to the replacement
   function and True are externally rooted. *)
Definition override_roots : gmultiset nat :=
  {[+ 3 +]} ⊎ {[+ 4 +]} ⊎ {[+ 8 +]} ⊎ {[+ 11 +]}.

Lemma override_live w : rooted (override_graph w) override_roots.
Proof.
  intros x. rewrite /override_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[[->| ->]| ->]| ->]; [by exists (operand 0)|by exists (operand 1)|
    by exists (operand 14)|by exists (operand 14)].
Qed.

Section Captures.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id) (rs : gmultiset Id).

  Lemma traced_special γ h rs mro x key y :
    class_field h mro x key = Some y -> tracing_state γ h rs ==∗
    tracing_state γ h (rs ⊎ {[+ y +]}) ∗ root γ y.
  Proof.
    iIntros (Hfield) "[Hs Hfacts]".
    iMod (root_special_method _ _ _ _ _ _ _ Hfield with "Hs") as "[Hs $]". by iFrame.
  Qed.

  Lemma traced_direct_function {W Slot E} (model : method_model W Id Slot E)
      γ rs x r key f w :
    let attrs := method_attrs model in
    let heap := graph attrs w in
    object_at heap x r -> find_special attrs key w x = Some f ->
    direct_plan model w f x = Some FunctionDescriptor ->
    tracing_state γ heap rs ==∗
      tracing_state γ heap (add_target rs (Target f (Some x))) ∗
      target_refs γ (Target f (Some x)) ∗ ⌜direct_target model f x w = Some (Target f (Some x))⌝.
  Proof.
    iIntros (attrs heap Hx Hkey Hplan) "[Hs Hfacts]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    have Hlive : live heap f by eapply class_field_live; eassumption.
    iMod (root_direct_target γ model w rs x r f FunctionDescriptor Hx Hplan Hlive
      with "Hs") as "(Hs & Ht & Hselected)".
    by iFrame.
  Qed.
End Captures.

Section Replacement.
  Context `{!objectsG Σ nat}.
  Implicit Types (γ : object_names) (rs : gmultiset nat).
  Local Notation before := (override_graph initial_override).
  Local Notation updated := (override_graph checked).

  (* Both class-lookup temporaries survive the comparison, including
     descriptor 6 whose class edge is removed by the callback. *)
  Lemma trace_override_check γ rs :
    tracing_state γ before rs ==∗ tracing_state γ updated rs ∗
    ⌜overloaded override_checks reverse_add 3 4 initial_override (Returned true) checked⌝ ∗
    ⌜find_special override_attrs reverse_add checked 4 = Some 8⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_special _ _ _ (ancestors override_attrs initial_override)
      4 reverse_add 6 with "Hs") as "[Hs Hright]"; first done.
    iMod (traced_special _ _ _ (ancestors override_attrs initial_override)
      3 reverse_add 5 with "Hs") as "[Hs Hleft]"; first done.
    iMod (traced_direct_function override_methods _ _ 5 (operand 2)
      (comparison_name Unequal) 7 class_reads with "Hs") as "(Hs & Hne & _)"; [done|done|done|].
    iMod (traced_put_attribute _ _ _ 1 (derived_type initial_override) reverse_add 8
      with "Hs") as "Hs"; [done|by exists (operand 14)|].
    iEval (rewrite updated_override) in "Hs".
    iMod (traced_return _ _ _ _ 11 with "Hs Hne") as "[Hs Hbool]"; first by exists (operand 14).
    iMod (traced_drop with "Hs Hbool") as "Hs".
    iMod (traced_drop with "Hs Hleft") as "Hs".
    iMod (traced_drop with "Hs Hright") as "$".
    iPureIntro. split; [by apply override_checked|exact (proj2 (proj2 override_selected))].
  Qed.

  Lemma trace_override_add γ rs :
    tracing_state γ before rs ==∗
    tracing_state γ (override_graph override_final) (rs ⊎ {[+ 4 +]}) ∗ root γ 4 ∗
    ⌜binary_call override_operators (Binary Operators.Add Ordinary) 3 4
      initial_override (Returned 4) override_final⌝.
  Proof.
    iIntros "Hs".
    iMod (trace_override_check with "Hs") as "(Hs & _ & %Hnew)".
    iMod (traced_direct_function override_methods _ _ 4 (operand 1)
      reverse_add 8 checked (eq_refl _) Hnew (eq_refl _) with "Hs") as "(Hs & Hnew & _)".
    iMod (traced_return _ _ _ _ 4 with "Hs Hnew") as "[$ $]"; first by exists (operand 1).
    iPureIntro. by apply override_add.
  Qed.

  Example override_alias :
    ⊢ |==> ∃ γ, tracing_state γ (override_graph override_final)
      (override_roots ⊎ {[+ 4 +]}) ∗ root γ 3 ∗ root γ 4 ∗ root γ 8 ∗ root γ 11 ∗ root γ 4 ∗
      ⌜binary_call override_operators (Binary Operators.Add Ordinary) 3 4
        initial_override (Returned 4) override_final⌝.
  Proof.
    iMod (bootstrap_graph _ _ (override_valid initial_override) (override_live _))
      as (γ) "(Hs & _ & Hroots)".
    iEval (rewrite /override_roots !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iMod (trace_override_add with "Hs") as "(Hs & Hr & Hrun)".
    iExists γ. iDestruct "Hroots" as "[[[H3 H4] H8] H11]". by iFrame.
  Qed.
End Replacement.
