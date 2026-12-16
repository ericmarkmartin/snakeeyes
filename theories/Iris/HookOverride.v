From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Lookup Methods AttributeHook HookOverride.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing TracingUpdates GraphBootstrap
  Methods MethodGraph.

Lemma hook_closed phase : heap_closed (hook_graph phase).
Proof.
  have Hmeta : is_class (hook_graph phase) 1 by exists hook_meta, []; destruct phase.
  have Hdesc : is_class (hook_graph phase) 9 by exists hook_meta, []; destruct phase.
  have Hcls : is_class (hook_graph phase) 0 by exists (hook_type phase), []; destruct phase.
  have Hclass : record_valid (hook_graph phase) hook_meta.
  { apply initial_record_valid; first done. intros y. by rewrite elem_of_nil. }
  intros x d Hx.
  have Hrecord : d = hook_type phase \/ d = hook_meta \/ d = hook_subject \/
      d = old_hook \/ d = hook_object.
  { destruct phase; rewrite /object_at /hook_graph !lookup_insert_Some
      lookup_gset_to_gmap_Some in Hx; naive_solver. }
  destruct Hrecord as [->|[->|[->|[->| ->]]]].
  - apply put_attribute_valid.
    + destruct phase; [by exists old_hook|by exists hook_object|by exists hook_object].
    + apply put_attribute_valid; first by exists hook_object; destruct phase. done.
  - done.
  - by apply initial_record_valid.
  - apply put_attribute_valid; first by exists hook_object; destruct phase.
    by apply initial_record_valid.
  - by apply initial_record_valid.
Qed.

Definition hook_roots : gmultiset nat := {[+ 2 +]} ⊎ {[+ 5 +]} ⊎ {[+ 6 +]} ⊎ {[+ 7 +]}.
Lemma hook_rooted : rooted (hook_graph HookInstalled) hook_roots.
Proof.
  intros x. rewrite /hook_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[[->| ->]| ->]| ->]; [by exists hook_subject|by exists hook_object|
    by exists hook_object|by exists hook_object].
Qed.

Definition changed_hook_type :=
  <[0 := Some (put_attribute (hook_type HookInstalled) getattr_name 5)]> (hook_graph HookInstalled).

Lemma hook_changed : changed_hook_type = hook_graph HookReplaced.
Proof.
  rewrite /changed_hook_type /hook_graph insert_insert_eq /hook_type /put_attribute /=
    insert_insert_eq. done.
Qed.

Lemma hook_gone : <[4 := None]> (hook_graph HookReplaced) = hook_graph HookRetired.
Proof.
  rewrite /hook_graph (insert_insert_ne _ 4 0) // (insert_insert_ne _ 4 1) //
    (insert_insert_ne _ 4 2) // (insert_insert_ne _ 4 9) // insert_insert_eq.
Qed.

Lemma hook_exchange (rs : gmultiset nat) (x y : nat) :
  rs ⊎ {[+ x +]} ⊎ {[+ y +]} = rs ⊎ {[+ y +]} ⊎ {[+ x +]}.
Proof. apply gmultiset_eq. intros z. rewrite !multiplicity_disj_union. lia. Qed.

Section Graph.
  Context `{!objectsG Σ nat}.
  Implicit Types (γ : object_names) (rs : gmultiset nat).
  Local Notation before := (hook_graph HookInstalled).
  Local Notation changed := (hook_graph HookReplaced).
  Local Notation final := (hook_graph HookRetired).
  Local Notation read := (get switching_lookup Attribute 2 6).

  (* Dropping the primary's target and raw descriptor both happen
     while the pending exception is protected. Its cleanup comes last. *)
  Lemma traced_primary γ rs phase :
    tracing_state γ (hook_graph phase) rs ==∗
    tracing_state γ (hook_graph (match phase with HookInstalled => HookReplaced | p => p end)) rs.
  Proof.
    iIntros "Hs".
    iMod (traced_root _ _ _ 3 with "Hs") as "[Hs Hd]"; first by exists hook_object; destruct phase.
    iMod (traced_capture _ _ _ (Target 3 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists hook_object; destruct phase|by exists hook_subject; destruct phase]. }
    iAssert (|==> tracing_state γ
      (hook_graph (match phase with HookInstalled => HookReplaced | p => p end))
      (add_target (rs ⊎ {[+ 3 +]}) (Target 3 (Some 2))))%I with "[Hs]" as ">Hs".
    { destruct phase; try by iFrame.
      rewrite -hook_changed. iApply (traced_put_attribute with "Hs");
        [done|by exists hook_object]. }
    iMod (traced_return _ _ _ _ 7 with "Hs Ht") as "[Hs He]"; first by exists hook_object; destruct phase.
    iEval (rewrite hook_exchange) in "Hs".
    iMod (traced_drop with "Hs Hd") as "Hs". by iApply (traced_drop with "Hs He").
  Qed.

  (* Capturing descriptor 4 keeps it alive after its class entry is
     replaced. Its getter's result takes only the explicit name. *)
  Lemma traced_hook_value γ rs :
    tracing_state γ before rs ==∗
      tracing_state γ changed (rs ⊎ {[+ 6 +]} ⊎ {[+ 4 +]}) ∗ root γ 4 ∗ root γ 6.
  Proof.
    iIntros "Hs".
    iMod (traced_root _ _ _ 4 with "Hs") as "[Hs Hd]"; first by exists old_hook.
    iMod (traced_primary with "Hs") as "Hs".
    iMod (traced_capture _ _ _ (Target 8 None) with "Hs") as "[Hs Ht]".
    { split; [by exists hook_object|done]. }
    iMod (traced_return _ _ _ _ 6 with "Hs Ht") as "[Hs Hname]"; first by exists hook_object.
    iEval (rewrite hook_exchange) in "Hs".
    iModIntro. by iFrame.
  Qed.

  (* The unrelated exception stays rooted across the primary target
     release. The owner of the captured descriptor decides its fate. *)
  Lemma traced_hook_error γ rs :
    tracing_state γ before rs ==∗
      tracing_state γ changed (rs ⊎ {[+ 7 +]} ⊎ {[+ 4 +]}) ∗ root γ 4 ∗ root γ 7.
  Proof.
    iIntros "Hs".
    iMod (traced_root _ _ _ 4 with "Hs") as "[Hs Hd]"; first by exists old_hook.
    iMod (traced_root _ _ _ 3 with "Hs") as "[Hs Hf]"; first by exists hook_object.
    iMod (traced_capture _ _ _ (Target 3 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists hook_object|by exists hook_subject]. }
    iMod (traced_put_attribute γ (hook_graph HookInstalled) _ 0 (hook_type HookInstalled) getattr_name 5
      with "Hs") as "Hs"; [done|by exists hook_object|].
    iEval (fold changed_hook_type) in "Hs".
    iEval (rewrite hook_changed) in "Hs".
    iMod (traced_return _ _ _ _ 7 with "Hs Ht") as "[Hs He]"; first by exists hook_object.
    iEval (rewrite hook_exchange) in "Hs".
    iMod (traced_drop with "Hs Hf") as "Hs".
    iEval (rewrite hook_exchange) in "Hs".
    iModIntro. by iFrame.
  Qed.

  Lemma traced_first_hook γ rs :
    4 ∉ rs -> tracing_state γ before rs ==∗
      tracing_state γ final (rs ⊎ {[+ 6 +]}) ∗ root γ 6 ∗ retired γ 4 ∗
        ⌜read hook_start (Returned 6) hook_first⌝.
  Proof.
    iIntros (Hfree) "Hs".
    iMod (traced_hook_value with "Hs") as "(Hs & Hd & Hname)".
    iMod (traced_last γ changed (rs ⊎ {[+ 6 +]}) 4 old_hook (eq_refl _)
      with "Hs Hd") as "[Hs Hgone]".
    { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. naive_solver. }
    { rewrite hook_gone. by apply hook_closed. }
    iEval (rewrite hook_gone) in "Hs". iFrame. iPureIntro. by apply first_hook.
  Qed.

  Lemma traced_second_hook γ rs :
    tracing_state γ final rs ==∗
      tracing_state γ final (rs ⊎ {[+ 2 +]}) ∗ root γ 2 ∗
        ⌜read hook_first (Returned 2) hook_second⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_root _ _ _ 5 with "Hs") as "[Hs Hd]"; first by exists hook_object.
    iMod (traced_primary with "Hs") as "Hs".
    iMod (traced_capture _ _ _ (Target 5 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists hook_object|by exists hook_subject]. }
    iMod (traced_return _ _ _ _ 2 with "Hs Ht") as "[Hs Hr]"; first by exists hook_subject.
    iEval (rewrite hook_exchange) in "Hs". iMod (traced_drop with "Hs Hd") as "Hs".
    iFrame. iPureIntro. by apply second_hook.
  Qed.

  Example replaced_fallback :
    ⊢ |==> ∃ γ, tracing_state γ final (hook_roots ⊎ {[+ 6 +]} ⊎ {[+ 2 +]}) ∗
      retired γ 4 ∗ root γ 2 ∗ root γ 5 ∗ root γ 6 ∗ root γ 7 ∗ root γ 6 ∗ root γ 2 ∗
      ⌜read hook_start (Returned 6) hook_first ∧ read hook_first (Returned 2) hook_second⌝.
  Proof.
    iMod (bootstrap_graph _ _ (hook_closed HookInstalled) hook_rooted)
      as (γ) "(Hs & _ & Hroots)".
    iMod (traced_first_hook with "Hs") as "(Hs & Hname & Hgone & %Hfirst)".
    { rewrite /hook_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
      naive_solver. }
    iMod (traced_second_hook with "Hs") as "(Hs & Hself & %Hsecond)".
    iEval (rewrite /hook_roots !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[[H2 H5] H6] H7]". iExists γ. by iFrame.
  Qed.
End Graph.
