From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Finalizers Result Iteration
  IteratorDispatch Methods MethodIteration IteratorCleanup.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing TracingUpdates GraphBootstrap
  Methods MethodGraph Finalizers Reference.

Lemma cursor_valid phase : heap_closed (cleanup_graph phase).
Proof.
  have Hmeta : is_class (cleanup_graph phase) 1 by exists ordinary_class, []; destruct phase.
  have Hcls : is_class (cleanup_graph phase) 0 by exists (cursor_type phase), []; destruct phase.
  have Hclass : record_valid (cleanup_graph phase) ordinary_class.
  { apply initial_record_valid; first done. intros y. by rewrite elem_of_nil. }
  intros x d Hx.
  have Hrecord : d = cursor_type phase \/ d = ordinary_class \/ d = cursor_object \/ d = ordinary_object.
  { destruct phase; rewrite /object_at /cleanup_graph /cursor_base !lookup_insert_Some
      lookup_gset_to_gmap_Some in Hx; naive_solver. }
  destruct Hrecord as [->|[->|[->| ->]]].
  - change (record_valid (cleanup_graph phase) (put_attribute
      (put_attribute ordinary_class next_name 5) iter_name (iter_function phase))).
    apply put_attribute_valid; first by exists ordinary_object; destruct phase.
    apply put_attribute_valid; first by exists ordinary_object; destruct phase. done.
  - done.
  - by apply initial_record_valid.
  - by apply initial_record_valid.
Qed.

Definition cleanup_roots : gmultiset nat := {[+ 2 +]} ⊎ {[+ 4 +]} ⊎ {[+ 7 +]} ⊎ {[+ 8 +]}.

Lemma cursor_rooted : rooted (cleanup_graph BeforeCall) cleanup_roots.
Proof.
  intros x. rewrite /cleanup_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[[->| ->]| ->]| ->]; [by exists cursor_object|by exists ordinary_object|
    by exists ordinary_object|by exists ordinary_object].
Qed.

Definition changed_class :=
  <[0 := Some (put_attribute (cursor_type HoldingInvalid) iter_name 4)]>
    (cleanup_graph HoldingInvalid).

Lemma invalid_retired : <[6 := None]> changed_class = cleanup_graph AfterRelease.
Proof.
  rewrite /changed_class /cleanup_graph /cursor_base.
  rewrite (insert_insert_ne _ 0 6) // !insert_insert_eq.
Qed.

Section Cleanup.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat bool}.
  Implicit Types (γ : object_names) (κ : gname) (rs : gmultiset nat).
  Local Notation before := (cleanup_graph BeforeCall).
  Local Notation invalid := (cleanup_graph HoldingInvalid).
  Local Notation updated := (cleanup_graph AfterRelease).
  Local Notation roots := cleanup_roots.
  Local Notation pending_ref γ e := (indicator_root γ cursor_exception (Some e)).
  Local Notation first := (get_iterator cleanup_iterator Synchronous 2).

  (* The result root is obtained before dropping the initial method's
     capture. Establish the pending error before finalization. *)
  Lemma malformed_result γ rs :
    tracing_state γ before rs ==∗
    tracing_state γ invalid ((rs ⊎ {[+ 7 +]}) ⊎ {[+ 6 +]}) ∗
    root γ 6 ∗ pending_ref γ BadIterator.
  Proof.
    iIntros "Hs".
    iMod (traced_capture _ _ _ (Target 3 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists ordinary_object|by exists cursor_object]. }
    iMod (traced_allocate _ _ _ 6 ordinary_object with "Hs") as "Hs".
    { done. }
    { apply (cursor_valid HoldingInvalid 6). done. }
    iMod (traced_return _ _ _ _ 6 with "Hs Ht") as "[Hs Hbad]"; first by exists ordinary_object.
    iMod (traced_root _ _ _ 7 with "Hs") as "[Hs Herr]"; first by exists ordinary_object.
    have Hcomm : rs ⊎ {[+ 6 +]} ⊎ {[+ 7 +]} = rs ⊎ {[+ 7 +]} ⊎ {[+ 6 +]}.
    { apply gmultiset_eq. intros x. rewrite !multiplicity_disj_union. lia. }
    iEval (rewrite Hcomm) in "Hs". by iFrame.
  Qed.

  (* A fresh registration is sufficient for this newly allocated
     temporary. Retain the authoritative table even after retirement. *)
  Lemma invalid_finalizer γ rs :
    6 ∉ rs -> tracing_state γ invalid (rs ⊎ {[+ 6 +]}) -∗ root γ 6 ==∗
    ∃ κ, tracing_state γ updated rs ∗ table κ {[6 := true]} ∗ finalized κ 6 ∗ retired γ 6.
  Proof.
    iIntros (Hfresh) "Hs Hbad".
    iMod (allocate_registry with "Hs") as (κ) "Hs".
    iMod (arm_finalizer _ _ _ 6 with "Hs") as "Hs"; [done|by exists ordinary_object|].
    iMod (begin_callback _ _ _ 6 with "Hs") as "(Hs & #Hdone & Hself)"; first done.
    iDestruct "Hs" as "(Hs & Htable & _)".
    iMod (traced_put_attribute _ _ _ 0 (cursor_type HoldingInvalid) iter_name 4
      with "Hs") as "Hs"; [done|by exists ordinary_object|].
    iMod (traced_drop with "Hs Hself") as "Hs".
    iMod (traced_last γ changed_class rs 6 ordinary_object (eq_refl _) Hfresh
      with "Hs Hbad") as "[Hs #Hdead]".
    { rewrite invalid_retired. by apply cursor_valid. }
    iEval (rewrite invalid_retired) in "Hs".
    iEval (rewrite /start /register /= insert_insert_eq) in "Htable".
    iExists κ. iFrame "Hs Htable". by iFrame "#".
  Qed.

  Lemma cursor_retry γ rs :
    tracing_state γ updated rs ==∗
    tracing_state γ updated (rs ⊎ {[+ 2 +]}) ∗ root γ 2 ∗
    ⌜first cleanup_error (Returned 2) cleanup_retry⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_capture _ _ _ (Target 4 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists ordinary_object|by exists cursor_object]. }
    iMod (traced_return _ _ _ _ 2 with "Hs Ht") as "[$ $]"; first by exists cursor_object.
    iPureIntro. by apply cleanup_second.
  Qed.

  Lemma cursor_exhausted γ rs :
    tracing_state γ updated rs ==∗ tracing_state γ updated rs ∗
    ⌜cleanup_next 2 cleanup_retry (Returned None) cleanup_complete⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_capture _ _ _ (Target 5 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists ordinary_object|by exists cursor_object]. }
    (* Here the escaping root belongs to the pending stop exception. *)
    iMod (traced_return _ _ _ _ 8 with "Hs Ht") as "[Hs Hstop]"; first by exists ordinary_object.
    iMod (traced_drop with "Hs Hstop") as "$".
    iPureIntro. by apply cleanup_done.
  Qed.

  Example invalid_then_retry :
    ⊢ |==> ∃ γ κ, tracing_state γ updated (roots ⊎ {[+ 2 +]}) ∗
      table κ {[6 := true]} ∗ finalized κ 6 ∗ retired γ 6 ∗
      root γ 2 ∗ root γ 4 ∗ root γ 7 ∗ root γ 8 ∗ root γ 2 ∗
      ⌜first cleanup_start (Raised BadIterator) cleanup_error⌝ ∗
      ⌜first cleanup_error (Returned 2) cleanup_retry⌝ ∗
      ⌜cleanup_next 2 cleanup_retry (Returned None) cleanup_complete⌝.
  Proof.
    iMod (bootstrap_graph _ _ (cursor_valid BeforeCall) cursor_rooted)
      as (γ) "(Hs & _ & Hroots)".
    iMod (malformed_result with "Hs") as "(Hs & Hbad & Herr)".
    iMod (invalid_finalizer with "Hs Hbad") as (κ) "(Hs & Htable & Hdone & Hdead)".
    { rewrite /cleanup_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
      naive_solver. }
    (* The caller handles the failure before trying the updated class. *)
    iMod (traced_drop with "Hs Herr") as "Hs".
    iMod (cursor_retry with "Hs") as "(Hs & Hr & Hretry)".
    iMod (cursor_exhausted with "Hs") as "[Hs Hnext]".
    iEval (rewrite /cleanup_roots !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[[H2 H4] H7] H8]". iExists γ, κ. iFrame.
    iPureIntro. by apply cleanup_first.
  Qed.
End Cleanup.
