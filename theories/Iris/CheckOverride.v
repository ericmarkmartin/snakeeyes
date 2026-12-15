From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes Tracing Result EffectTrace Methods Calls
  TypeChecks MethodCheck CheckOverride.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing Methods GraphBootstrap MethodGraph
  TracingUpdates.

Lemma check_graph_closed w : heap_closed (check_graph w).
Proof.
  have Hmeta : is_class (check_graph w) 0 by exists (class_cell 0 [1]), [1].
  have Hobj : is_class (check_graph w) 1 by exists (class_cell 0 []), [].
  have Htuple : is_class (check_graph w) 2 by exists (class_cell 0 [1]), [1].
  have Hfirst : is_class (check_graph w) 3 by exists (attributed 0 [0] 10), [0].
  have Hsecond : is_class (check_graph w) 4.
  { exists (second_meta w), [19]. split; first done.
    by unfold second_meta; destruct (installed w). }
  have Hparent : is_class (check_graph w) 19 by exists (attributed 0 [0] 11), [0].
  have Hclass : forall cls base,
    is_class (check_graph w) cls -> is_class (check_graph w) base ->
    record_valid (check_graph w) (class_cell cls [base]).
  { intros cls base Hcls Hbase. apply initial_record_valid; first done.
    intros y. rewrite elem_of_cons elem_of_nil. by intros [->|[]]. }
  intros x d Hx. rewrite /object_at /check_graph !lookup_insert_Some lookup_gset_to_gmap_Some in Hx.
  repeat (destruct Hx as [[_ Hrec]|[_ Hx]]; first injection Hrec as <-).
  - unfold second_meta. destruct (installed w); last by apply Hclass.
    apply put_attribute_valid; [by exists plain|by apply Hclass].
  - by apply Hclass.
  - apply initial_record_valid; first done. intros y. by rewrite elem_of_nil.
  - by apply Hclass.
  - apply put_attribute_valid; [by exists plain|by apply Hclass].
  - apply put_attribute_valid; [by exists plain|by apply Hclass].
  - apply put_attribute_valid; [by exists plain|by apply Hclass].
  - apply initial_record_valid; first done. intros y. rewrite !elem_of_cons elem_of_nil.
    intros [->|[->|[]]]; [by exists (attributed 3 [1] 11)|by exists inner_tuple].
  - apply initial_record_valid; first done. intros y. rewrite !elem_of_cons elem_of_nil.
    intros [->|[->|[]]]; [by exists (attributed 4 [1] 11)|by exists plain].
  - apply put_attribute_valid; [by exists plain|by apply Hclass].
  - destruct Hx as [_ Heq]. injection Heq as <-. by apply initial_record_valid.
Qed.

Lemma check_graph_updated mode :
  <[4 := Some (put_attribute (class_cell 0 [19]) key 12)]> (check_graph (first_entry mode)) =
    check_graph (second_entry mode).
Proof. by rewrite /check_graph insert_insert_eq. Qed.

Lemma graph_at_exit mode :
  check_graph (final_world mode) = check_graph (second_entry mode).
Proof. by destruct mode. Qed.

(* Arguments 7 and 8. The callback environment roots the replacement
   descriptor, two checkers, two answers and the attribute name. *)
Definition caller_roots : gmultiset nat :=
  {[+ 7 +]} ⊎ {[+ 8 +]} ⊎ {[+ 12 +]} ⊎ {[+ 14 +]} ⊎ {[+ 15 +]} ⊎ {[+ 16 +]} ⊎
  {[+ 17 +]} ⊎ {[+ 18 +]}.

Lemma check_roots w : rooted (check_graph w) caller_roots.
Proof.
  intros x. rewrite /caller_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[[[[[[->| ->]| ->]| ->]| ->]| ->]| ->]| ->]; try by exists plain.
  by exists outer_tuple.
Qed.

Section Replacement.
  Context `{!objectsG Σ nat}.
  Implicit Types (γ : object_names) (rs : gmultiset nat).

  Lemma traced_checker γ rs w target d :
    find_checker override_profile InstanceTest w target = Some d ->
    tracing_state γ (check_graph w) rs ==∗
      tracing_state γ (check_graph w) (rs ⊎ {[+ d +]}) ∗ root γ d.
  Proof.
    intros Hfield. apply traced_root.
    exact (class_field_live _ _ _ _ _ (check_graph_closed w) Hfield).
  Qed.

  Lemma traced_answer γ h rs f v :
    live h v -> tracing_state γ h (rs ⊎ {[+ f +]}) -∗ root γ f ==∗
      tracing_state γ h (rs ⊎ {[+ v +]}) ∗ root γ v.
  Proof.
    iIntros (Hv) "Hs Hf". iApply (traced_return _ _ rs (Target f None) v Hv with "Hs [Hf]").
    by iFrame.
  Qed.

  (* The checker is still owned when it replaces the second method.
     Capturing the answer before dropping the checker keeps aliases safe. *)
  Lemma replace_during_check γ rs mode :
    tracing_state γ (check_graph (first_entry mode)) rs ==∗
    tracing_state γ (check_graph (second_entry mode)) rs ∗
      ⌜effect_at (entry 5) (first_entry mode) (Returned false) (first_after mode)⌝ ∗
      ⌜find_checker override_profile InstanceTest (second_entry mode) 6 = Some 12⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_checker _ _ _ 5 10 with "Hs") as "[Hs Hd]"; first done.
    iMod (traced_answer _ _ _ _ 14 with "Hs Hd") as "[Hs Hf]"; first by exists plain.
    iMod (traced_put_attribute _ _ _ 4 (class_cell 0 [19]) key 12 with "Hs") as "Hs";
      [done|by exists plain|].
    iEval (rewrite check_graph_updated) in "Hs".
    iMod (traced_answer _ _ _ _ 16 with "Hs Hf") as "[Hs Hv]"; first by exists plain.
    iMod (traced_drop with "Hs Hv") as "$". iModIntro. iPureIntro.
    split; [apply first_checker|done].
  Qed.

  (* Binding failure leaves only the descriptor to release. The
     checker survives a failed guard or failed call until its release.
     Only a successful call supplies an answer for truth conversion. *)
  Lemma release_selected γ rs mode :
    tracing_state γ (check_graph (second_entry mode)) rs ==∗
    tracing_state γ (check_graph (final_world mode)) rs ∗
      ⌜effect_at (entry 6) (second_entry mode) (final_answer mode) (second_after mode)⌝.
  Proof.
    rewrite graph_at_exit. iIntros "Hs".
    iMod (traced_checker _ _ _ 6 12 with "Hs") as "[Hs Hd]"; first done.
    iSplitL; last by iPureIntro; apply second_checker.
    destruct mode.
    - iMod (traced_answer _ _ _ _ 15 with "Hs Hd") as "[Hs Hf]"; first by exists plain.
      iMod (traced_answer _ _ _ _ 17 with "Hs Hf") as "[Hs Hv]"; first by exists plain.
      by iApply (traced_drop with "Hs Hv").
    - by iApply (traced_drop with "Hs Hd").
    - iMod (traced_answer _ _ _ _ 15 with "Hs Hd") as "[Hs Hf]"; first by exists plain.
      by iApply (traced_drop with "Hs Hf").
    - iMod (traced_answer _ _ _ _ 15 with "Hs Hd") as "[Hs Hf]"; first by exists plain.
      by iApply (traced_drop with "Hs Hf").
    - iMod (traced_answer _ _ _ _ 15 with "Hs Hd") as "[Hs Hf]"; first by exists plain.
      iMod (traced_answer _ _ _ _ 17 with "Hs Hf") as "[Hs Hv]"; first by exists plain.
      by iApply (traced_drop with "Hs Hv").
  Qed.

  Theorem bootstrap_check mode :
    ⊢ |==> ∃ γ, tracing_state γ (check_graph (final_world mode)) caller_roots ∗
      ([∗ mset] x ∈ caller_roots, root γ x) ∗
      ⌜effect_at (entry 8) (begin_check mode) (final_answer mode) (final_world mode)⌝.
  Proof.
    iMod (bootstrap_graph _ _ (check_graph_closed (first_entry mode)) (check_roots _))
      as (γ) "(Hs & _ & Hroots)".
    iMod (replace_during_check _ _ mode with "Hs") as "(Hs & _ & _)".
    iMod (release_selected _ _ mode with "Hs") as "[Hs _]".
    iModIntro. iExists γ. iFrame. iPureIntro. apply override_test.
  Qed.
End Replacement.
