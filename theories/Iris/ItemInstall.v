From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Length Indexed Lookup Mutation
  Methods MethodIteration MethodItems ItemInstall.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing GraphBootstrap Methods
  MethodGraph TracingUpdates.

Lemma item_initial_valid : heap_closed (item_graph empty_items).
Proof.
  have Hmeta : is_class (item_graph empty_items) 1 by exists item_meta, [].
  have Hclass : is_class (item_graph empty_items) 0 by exists before_methods, [].
  have Hbase : record_valid (item_graph empty_items) item_meta.
  { apply initial_record_valid; first done. intros y. by rewrite elem_of_nil. }
  intros x d Hx.
  have Hcases : d = before_methods \/ d = item_meta \/ d = item_source \/ d = item_plain.
  { rewrite /object_at /item_graph !lookup_insert_Some lookup_gset_to_gmap_Some in Hx.
    change (item_class empty_items = before_methods) in * || idtac.
    have Heq : item_class empty_items = before_methods by done. naive_solver. }
  destruct Hcases as [->|[->|[->| ->]]].
  - change (record_valid (item_graph empty_items) (put_attribute item_meta getitem_name 4)).
    apply put_attribute_valid; first by exists item_plain. done.
  - done.
  - by apply initial_record_valid.
  - by apply initial_record_valid.
Qed.

Definition item_environment : gmultiset nat :=
  {[+ 5 +]} ⊎ {[+ 6 +]} ⊎ {[+ 7 +]} ⊎ {[+ 8 +]} ⊎ {[+ 9 +]}.
Definition item_roots : gmultiset nat :=
  item_environment ⊎ {[+ 2 +]} ⊎ {[+ 3 +]} ⊎ {[+ 2 +]}.

Lemma items_rooted : rooted (item_graph empty_items) item_roots.
Proof.
  intros x. rewrite /item_roots /item_environment
    !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[[[[[[->| ->]| ->]| ->]| ->]| ->]| ->]| ->];
    first [by exists item_plain|by exists item_source].
Qed.

Section Graph.
  Context `{!objectsG Σ nat}.
  Implicit Types (γ : object_names) (rs : gmultiset nat).
  Local Notation start := (item_graph empty_items).
  Local Notation converted := (item_graph conversion_world).
  Local Notation measured := (item_graph measured_world).

  Lemma install_writers γ rs :
    tracing_state γ start rs ==∗ tracing_state γ converted rs.
  Proof.
    iIntros "Hs".
    iMod (traced_put_attribute _ _ _ 0 before_methods setitem_name 6
      with "Hs") as "Hs"; [done|by exists item_plain|].
    iMod (traced_put_attribute _ _ _ 0 (put_attribute before_methods setitem_name 6)
      delitem_name 8 with "Hs") as "Hs"; [done|by exists item_plain|].
    by iEval (rewrite /item_graph !insert_insert_eq) in "Hs".
  Qed.

  Lemma install_getter γ rs :
    tracing_state γ converted rs ==∗ tracing_state γ measured rs.
  Proof.
    iIntros "Hs".
    iMod (traced_put_attribute _ _ _ 0 with_writers getitem_name 5
      with "Hs") as "Hs"; [done|by exists item_plain|].
    by iEval (rewrite /item_graph insert_insert_eq) in "Hs".
  Qed.

  (* For both the getter and the setter, the integer passed to the
     method aliases the returned object. Releasing the temporary key
     still leaves the owned result. *)
  Lemma boxed_alias γ rs f :
    live measured f -> tracing_state γ measured rs ==∗
    tracing_state γ measured (rs ⊎ {[+ 7 +]}) ∗ root γ 7.
  Proof.
    iIntros (Hf) "Hs".
    iMod (traced_root _ _ _ 7 with "Hs") as "[Hs Hbox]"; first by exists item_plain.
    iMod (traced_capture _ _ _ (Target f (Some 2)) with "Hs") as "[Hs Ht]".
    { split; first done. by exists item_source. }
    iMod (traced_return _ _ _ _ 7 with "Hs Ht") as "[Hs Hreturn]"; first by exists item_plain.
    iFrame "Hreturn". iApply (traced_drop with "Hs Hbox").
  Qed.

  Lemma trace_index_set {m} (count : length_value m) γ rs :
    length_Z count = 2%Z ->
    tracing_state γ start rs ==∗ tracing_state γ measured rs ∗
    ⌜write_call (installed_writes count) ItemWrite 2 3 (Some 2) empty_items
      (Returned tt) set_finished⌝.
  Proof.
    iIntros (Hcount) "Hs".
    iMod (install_writers with "Hs") as "Hs". iMod (install_getter with "Hs") as "Hs".
    iMod (boxed_alias _ _ 6 with "Hs") as "[Hs Hreturn]"; first by exists item_plain.
    iMod (traced_drop with "Hs Hreturn") as "$".
    iPureIntro. by apply item_index_set.
  Qed.

  Lemma trace_index_fetch {m} (count : length_value m) γ rs :
    length_Z count = 2%Z -> tracing_state γ converted rs ==∗
    tracing_state γ measured (rs ⊎ {[+ 7 +]}) ∗ root γ 7 ∗
    ⌜sequence_read (installed_sequence count) 2 conversion_world (-3) (Returned 7) fetch_finished⌝.
  Proof.
    iIntros (Hcount) "Hs".
    iMod (install_getter with "Hs") as "Hs".
    iMod (boxed_alias _ _ 5 with "Hs") as "[$ $]"; first by exists item_plain.
    iPureIntro. by apply adjusted_item_fetch.
  Qed.

  Lemma trace_mapping_pair {m} (count : length_value m) γ rs :
    tracing_state γ measured rs ==∗ tracing_state γ measured (rs ⊎ {[+ 3 +]}) ∗ root γ 3 ∗
    ⌜get (installed_reads count) Item 2 3 set_finished (Returned 3) read_finished⌝ ∗
    ⌜write_call (installed_writes count) ItemWrite 2 3 None read_finished
      (Returned tt) delete_finished⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_capture _ _ _ (Target 5 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists item_plain|by exists item_source]. }
    iMod (traced_return _ _ _ _ 3 with "Hs Ht") as "[Hs $]"; first by exists item_plain.
    iMod (traced_capture _ _ _ (Target 8 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists item_plain|by exists item_source]. }
    iMod (traced_return _ _ _ _ 9 with "Hs Ht") as "[Hs Hv]"; first by exists item_plain.
    iMod (traced_drop with "Hs Hv") as "$".
    iPureIntro. split; [by apply item_mapping_read|by apply item_mapping_delete].
  Qed.

  Example install_read_delete {m} (count : length_value m) :
    length_Z count = 2%Z ->
    ⊢ |==> ∃ γ, tracing_state γ (item_graph delete_finished) (item_roots ⊎ {[+ 3 +]}) ∗
      ([∗ mset] x ∈ item_environment, root γ x) ∗ root γ 2 ∗ root γ 3 ∗ root γ 2 ∗ root γ 3 ∗
      ⌜write_call (installed_writes count) ItemWrite 2 3 (Some 2) empty_items
        (Returned tt) set_finished⌝ ∗
      ⌜get (installed_reads count) Item 2 3 set_finished (Returned 3) read_finished⌝ ∗
      ⌜write_call (installed_writes count) ItemWrite 2 3 None read_finished
        (Returned tt) delete_finished⌝.
  Proof.
    iIntros (Hcount).
    iMod (bootstrap_graph _ _ item_initial_valid items_rooted) as (γ) "(Hs & _ & Hroots)".
    iMod (trace_index_set count _ _ Hcount with "Hs") as "[Hs Hset]".
    iMod (trace_mapping_pair count with "Hs") as "(Hs & Hr & Hget & Hdel)".
    iEval (rewrite /item_roots 3!big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[[Henv Hx] Hkey] Hy]". iExists γ.
    iFrame "Henv Hx Hkey Hy Hr Hset Hget Hdel". iExact "Hs".
  Qed.
End Graph.
