From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection.
From SnakeEyes.Iris Require Import Ownership Allocation Reference.

Section Collection.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id)
                 (roots : gmultiset Id) (group : gmap Id (object_record Id)).

  Definition group_facts γ group : iProp Σ :=
    ([∗ map] x ↦ d ∈ group, object_fact γ x 1 d)%I.

  Definition retired_facts γ group : iProp Σ :=
    ([∗ map] x ↦ _ ∈ group, retired γ x)%I.

  Global Instance retired_facts_persistent γ group : Persistent (retired_facts γ group).
  Proof. unfold retired_facts. apply _. Qed.

  Lemma group_matches γ h roots group :
    object_store γ h roots -∗ group_facts γ group -∗
    ⌜forall x d, group !! x = Some d -> object_at h x d⌝.
  Proof.
    iIntros "Hs Hgroup" (x d Hx).
    iApply (object_lookup with "Hs [Hgroup]").
    rewrite /group_facts. iApply (big_sepM_lookup with "Hgroup"). done.
  Qed.

  Lemma retired_member γ group x d :
    group !! x = Some d -> retired_facts γ group -∗ retired γ x.
  Proof.
    iIntros (Hx) "Hretired". rewrite /retired_facts.
    iApply (big_sepM_lookup with "Hretired"). done.
  Qed.

  (* Even if a handle is reused at the same address, it cannot be
     promoted as a borrow of the retired logical identity. *)
  Lemma retired_borrow_invalid {Handle Value : Type}
      (denotes : Value -> option Handle -> Prop) (handle : object_heap Id -> Id -> Handle)
      γ h roots group x d v :
    group !! x = Some d ->
    object_store γ h roots -∗ retired_facts γ group -∗
    ⌜~ current_borrow denotes live handle h (Some x) v⌝.
  Proof.
    iIntros (Hx) "Hs Hretired".
    iDestruct (retired_member _ _ _ _ Hx with "Hretired") as "Hx".
    iDestruct (retired_absent with "Hs Hx") as %[_ Habsent].
    iPureIntro. by intros [Hlive _].
  Qed.

  (* One joint update consumes the full facts of every member. There
     is no intermediate graph in which only part of a cycle is retired. *)
  Lemma collect_group γ h roots group :
    outside (λ x, x ∈ roots) group -> no_external_edges h group ->
    object_store γ h roots -∗ group_facts γ group ==∗
    object_store γ (retire_group h group) roots ∗ retired_facts γ group.
  Proof.
    iIntros (Hroots Hedges) "(%Hh & %Hlive & Hmap & Hauth) Hfacts".
    iMod (ghost_map_update_big (Some <$> group) (tombstones group)
      with "Hmap [Hfacts]") as "[Hmap Hdead]".
    { by rewrite /tombstones !dom_fmap_L. }
    { by rewrite big_sepM_fmap. }
    iSplitL "Hmap Hauth".
    - iModIntro. rewrite /object_store /retire_group. iFrame. iPureIntro.
      split; first by apply retire_group_closed.
      intros x Hx. apply surviving_live; [by apply Hroots|by apply Hlive].
    - iEval (rewrite /tombstones big_sepM_fmap) in "Hdead".
      rewrite /retired_facts. iApply big_sepM_bupd. iApply (big_sepM_impl with "Hdead").
      iIntros "!#" (x d) "_". iApply ghost_map_elem_persist.
  Qed.

  Lemma collect_all_unreachable γ h roots group :
    all_unreachable h (λ x, x ∈ roots) group ->
    object_store γ h roots -∗ group_facts γ group ==∗
    object_store γ (retire_group h group) roots ∗ retired_facts γ group ∗
    ⌜forall x, reachable_from h (λ y, y ∈ roots) x <->
               reachable_from (retire_group h group) (λ y, y ∈ roots) x⌝.
  Proof.
    iIntros (Hall) "Hs Hfacts".
    destruct (all_unreachable_safe _ _ _ Hall) as [Hroots Hedges].
    iMod (collect_group _ _ _ _ Hroots Hedges with "Hs Hfacts") as "[$ $]".
    iModIntro. iPureIntro. by apply reachability_preserved.
  Qed.
End Collection.

Module Cycle.
  (* Object 0 is a rooted class. Its instances 1 and 2 each store the
     other in an attribute. The only paths into this pair are internal. *)
  Definition cls : object_record nat := initial_record 0 (ClassBases []).
  Definition node : object_record nat := initial_record 0 Ordinary.
  Definition points_to y := put_attribute node [] y.

  Definition heap : object_heap nat :=
    <[2 := Some (points_to 1)]> (<[1 := Some (points_to 2)]> (<[0 := Some cls]> ∅)).
  Definition pair : gmap nat (object_record nat) :=
    <[2 := points_to 1]> (<[1 := points_to 2]> ∅).
  Definition origins (x : nat) := x ∈ ({[+ 0 +]} : gmultiset nat).

  Lemma pair_members x d :
    pair !! x = Some d <-> object_at heap x d /\ x <> 0.
  Proof.
    rewrite /pair /object_at /heap !lookup_insert_Some !lookup_empty. naive_solver.
  Qed.

  Lemma neither_individually : ~ no_incoming heap 1 /\ ~ no_incoming heap 2.
  Proof.
    split; intros H.
    - apply (H 2 (points_to 1)); [done|done|]. right; left. by exists [].
    - apply (H 1 (points_to 2)); [done|done|]. right; left. by exists [].
  Qed.

  Lemma class_outside : outside origins pair.
  Proof. intros x. rewrite /origins gmultiset_elem_of_singleton. by intros ->. Qed.

  Lemma isolated : no_external_edges heap pair.
  Proof.
    intros x d y Hx Hkeep Hedge.
    have [Hzero Hcls] : x = 0 /\ d = cls.
    { rewrite /object_at /heap !lookup_insert_Some lookup_empty in Hx.
      rewrite /pair !lookup_insert_None lookup_empty in Hkeep. naive_solver. }
    subst x d. destruct Hedge as [[Hclass|Hbase]|[(key & Hfield)|[Hextra|Htuple]]].
    - subst y. done.
    - by inversion Hbase.
    - by rewrite /= lookup_empty in Hfield.
    - by inversion Hextra.
    - by inversion Htuple.
  Qed.

  Lemma exactly_unreachable : all_unreachable heap origins pair.
  Proof.
    intros x d. split.
    - intros Hmember. split; first by apply pair_members.
      intros Hreach. have Hsafe := reachable_outside _ _ _ class_outside isolated x Hreach.
      congruence.
    - intros [Hx Hbad]. apply pair_members. split; first done.
      intros ->. apply Hbad, ReachRoot. by rewrite /origins gmultiset_elem_of_singleton.
  Qed.

  (* Start from no resources and publish both directions of the cycle.
     Retire exactly the unreachable pair and retain the class root. *)
  Example collect_cycle `{!objectsG Σ nat} :
    ⊢ |==> ∃ γ, object_store γ (retire_group heap pair) {[+ 0 +]} ∗
      object_fact γ 0 1 cls ∗ root γ 0 ∗ retired γ 1 ∗ retired γ 2 ∗
      ⌜live (retire_group heap pair) 0 /\ ~ no_incoming heap 1 /\ ~ no_incoming heap 2⌝.
  Proof.
    iMod (new_interpreter_class 0) as (γ) "[Hs Hclass]".
    iDestruct (initial_class_fact with "Hs Hclass") as %Hclass.
    iMod (root_acquire _ _ _ 0 with "Hs") as "[Hs Hroot]".
    { by apply live_class. }
    iEval (rewrite left_id_L) in "Hs".
    iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Hleft]"; [done|done|done|].
    iDestruct (initial_class_fact with "Hs Hclass") as %Hclass'.
    iMod (allocate_initialized _ _ _ 2 0 Ordinary with "Hs") as "[Hs Hright]"; [done|done|done|].
    iDestruct (object_lookup with "Hs Hright") as %Hright.
    iMod (object_put_attribute _ _ _ _ _ [] 2 with "Hs Hleft") as "[Hs Hleft]".
    { by eexists. }
    iDestruct (object_lookup with "Hs Hleft") as %Hleft.
    iMod (object_put_attribute _ _ _ _ _ [] 1 with "Hs Hright") as "[Hs Hright]".
    { by eexists. }
    iMod (collect_all_unreachable γ heap {[+ 0 +]} pair exactly_unreachable with "Hs [Hleft Hright]")
      as "(Hs & Hdead & _)".
    { rewrite /group_facts /pair !big_sepM_insert // big_sepM_empty. by iFrame. }
    iEval (rewrite /retired_facts /pair !big_sepM_insert // big_sepM_empty) in "Hdead".
    iDestruct "Hdead" as "(Htwo & Hone & _)".
    iDestruct (root_live with "Hs Hroot") as %Hlive.
    iModIntro. iExists γ. iFrame. iPureIntro. split; [done|apply neither_individually].
  Qed.
End Cycle.
