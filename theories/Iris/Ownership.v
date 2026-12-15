From iris.algebra Require Import auth gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.

(* The multiset counts logical roots issued to proof clients. No relation
   to an integer in the object's storage is required. The graph describes
   internal edges separately, so a root can coexist with arbitrary aliases. *)
Class objectsG (Σ : gFunctors) (Id : Type) `{Countable Id} := ObjectsG {
  #[local] objects_mapG :: ghost_mapG Σ Id (option (object_record Id));
  #[local] objects_rootsG :: inG Σ (authR (gmultisetUR Id))
}.

Definition objectsΣ (Id : Type) `{Countable Id} : gFunctors :=
  #[ghost_mapΣ Id (option (object_record Id)); GFunctor (authR (gmultisetUR Id))].

Global Instance subG_objectsΣ Σ (Id : Type) `{Countable Id} :
  subG (objectsΣ Id) Σ -> objectsG Σ Id.
Proof. solve_inG. Qed.

Record object_names := ObjectNames { heap_name : gname; root_name : gname }.

Section Ownership.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id) (roots : gmultiset Id).
  Implicit Types (x y : Id) (d : object_record Id).

  Definition object_store γ h roots : iProp Σ :=
    (⌜heap_closed h⌝ ∗ ⌜∀ x, x ∈ roots -> live h x⌝ ∗
     ghost_map_auth (heap_name γ) 1 h ∗ own (root_name γ) (● roots))%I.

  Definition object_fact γ x (q : Qp) d : iProp Σ :=
    (x ↪[heap_name γ]{#q} (Some d))%I.

  Definition retired γ x : iProp Σ :=
    (x ↪[heap_name γ]□ (None : option (object_record Id)))%I.

  Definition root γ x : iProp Σ :=
    own (root_name γ) (◯ ({[+ x +]} : gmultiset Id)).

  Global Instance retired_persistent γ x : Persistent (retired γ x).
  Proof. unfold retired. apply _. Qed.

  Global Instance object_fact_fractional γ x d :
    Fractional (λ q, object_fact γ x q d).
  Proof. unfold object_fact. apply _. Qed.
  Global Instance object_fact_as_fractional γ x q d :
    AsFractional (object_fact γ x q d) (λ q, object_fact γ x q d) q.
  Proof. split; [done|apply _]. Qed.

  Lemma new_interpreter : ⊢ |==> ∃ γ, object_store γ ∅ ∅.
  Proof.
    iMod (ghost_map_alloc_empty (K:=Id) (V:=option (object_record Id))) as (g) "Hmap".
    iMod (own_alloc (● (∅ : gmultiset Id))) as (r) "Hroots"; first by apply auth_auth_valid.
    iModIntro. iExists (ObjectNames g r). rewrite /object_store /=. iFrame.
    iPureIntro. split; [apply empty_closed|]. intros x. by rewrite gmultiset_elem_of_empty.
  Qed.

  Lemma object_lookup γ h roots x q d :
    object_store γ h roots -∗ object_fact γ x q d -∗ ⌜object_at h x d⌝.
  Proof.
    iIntros "(_ & _ & Hmap & _) Hfact". iApply (ghost_map_lookup with "Hmap Hfact").
  Qed.

  Lemma object_agree γ x q1 q2 d d' :
    object_fact γ x q1 d -∗ object_fact γ x q2 d' -∗ ⌜d = d'⌝.
  Proof.
    iIntros "H1 H2". iDestruct (ghost_map_elem_agree with "H1 H2") as %[=]. done.
  Qed.

  Lemma object_class γ h roots x q d :
    object_store γ h roots -∗ object_fact γ x q d -∗ ⌜is_class h (class_id d)⌝.
  Proof.
    iIntros "Hstore Hd". iDestruct (object_lookup with "Hstore Hd") as %Hx.
    iDestruct "Hstore" as "[%Hclosed _]". iPureIntro. eapply class_of_live; eassumption.
  Qed.

  Lemma object_allocate γ h roots x d :
    h !! x = None -> record_valid (<[x := Some d]> h) d ->
    object_store γ h roots ==∗
    object_store γ (<[x := Some d]> h) roots ∗ object_fact γ x 1 d.
  Proof.
    iIntros (Hfresh Hd) "(%Hh & %Hlive & Hmap & Hroots)".
    iMod (ghost_map_insert x (Some d) with "Hmap") as "[Hmap Hd]"; first done.
    iModIntro. rewrite /object_store /object_fact. iFrame.
    iPureIntro. split; [eapply heap_allocate; eassumption|].
    intros y Hy. by apply live_insert, Hlive.
  Qed.

  Lemma object_put_attribute γ h roots x d key y :
    live h y -> object_store γ h roots -∗ object_fact γ x 1 d ==∗
    object_store γ (<[x := Some (put_attribute d key y)]> h) roots ∗
    object_fact γ x 1 (put_attribute d key y).
  Proof.
    iIntros (Hy) "Hstore Hd". iDestruct (object_lookup with "Hstore Hd") as %Hx.
    iDestruct "Hstore" as "(%Hh & %Hlive & Hmap & Hroots)".
    iMod (ghost_map_update (Some (put_attribute d key y)) with "Hmap Hd") as "[Hmap Hd]".
    iModIntro. rewrite /object_store /object_fact. iFrame.
    iPureIntro. split; [eapply heap_put_attribute; eassumption|].
    intros z Hz. by apply live_insert, Hlive.
  Qed.

  Lemma root_present γ h roots x :
    object_store γ h roots -∗ root γ x -∗ ⌜x ∈ roots⌝.
  Proof.
    iIntros "(_ & _ & _ & Hroots) Hx".
    iDestruct (own_valid_2 with "Hroots Hx") as %Hv.
    iPureIntro. apply auth_both_valid_discrete in Hv as [Hsub _].
    by apply gmultiset_singleton_subseteq_l, gmultiset_included.
  Qed.

  Lemma root_live γ h roots x :
    object_store γ h roots -∗ root γ x -∗ ⌜live h x⌝.
  Proof.
    iIntros "Hstore Hx". iDestruct (root_present with "Hstore Hx") as %Hx.
    iDestruct "Hstore" as "(_ & %Hlive & _)". by iPureIntro; apply Hlive.
  Qed.

  Lemma aliases_count γ h roots x :
    object_store γ h roots -∗ root γ x -∗ root γ x -∗ ⌜2 ≤ multiplicity x roots⌝.
  Proof.
    iIntros "(_ & _ & _ & Hroots) H1 H2".
    iCombine "H1 H2" as "Hboth".
    iDestruct (own_valid_2 with "Hroots Hboth") as %Hv.
    iPureIntro. apply auth_both_valid_discrete in Hv as [Hsub _].
    apply gmultiset_included in Hsub. specialize (Hsub x).
    by rewrite gmultiset_op multiplicity_disj_union multiplicity_singleton_eq in Hsub.
  Qed.

  Lemma root_acquire γ h roots x :
    live h x -> object_store γ h roots ==∗
    object_store γ h (roots ⊎ {[+ x +]}) ∗ root γ x.
  Proof.
    iIntros (Hx) "(%Hh & %Hlive & Hmap & Hroots)".
    iMod (own_update _ _ (● (roots ⊎ {[+ x +]}) ⋅ ◯ ({[+ x +]} : gmultiset Id))
         with "Hroots") as "[Hroots Hx]".
    { apply auth_update_alloc, gmultiset_local_update. by rewrite right_id_L. }
    iModIntro. rewrite /object_store /root. iFrame. iPureIntro.
    split; first done. intros y. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
    intros [Hy| ->]; auto.
  Qed.

  Lemma root_duplicate γ h roots x :
    object_store γ h roots -∗ root γ x ==∗
    object_store γ h (roots ⊎ {[+ x +]}) ∗ root γ x ∗ root γ x.
  Proof.
    iIntros "Hstore Hx". iDestruct (root_live with "Hstore Hx") as %Hx.
    iMod (root_acquire _ _ _ x Hx with "Hstore") as "[$ $]". done.
  Qed.

  Lemma root_release γ h roots x :
    object_store γ h roots -∗ root γ x ==∗ object_store γ h (roots ∖ {[+ x +]}).
  Proof.
    iIntros "Hstore Hx". iDestruct (root_present with "Hstore Hx") as %Hx.
    iDestruct "Hstore" as "(%Hh & %Hlive & Hmap & Hroots)".
    iMod (own_update_2 _ _ _ (● (roots ∖ {[+ x +]})) with "Hroots Hx") as "Hroots".
    { apply auth_update_dealloc, gmultiset_local_update.
      rewrite right_id_L comm_L. by apply gmultiset_disj_union_difference'. }
    iModIntro. rewrite /object_store. iFrame. iPureIntro. split; first done.
    intros y Hy. apply Hlive. rewrite elem_of_multiplicity multiplicity_difference in Hy.
    rewrite elem_of_multiplicity. lia.
  Qed.

  Lemma object_retire γ h roots x d :
    x ∉ roots -> no_incoming h x ->
    object_store γ h roots -∗ object_fact γ x 1 d ==∗
    object_store γ (<[x := None]> h) roots ∗ retired γ x.
  Proof.
    iIntros (Hfree Hedges) "(%Hh & %Hlive & Hmap & Hroots) Hd".
    iMod (ghost_map_update None with "Hmap Hd") as "[Hmap Hdead]".
    iMod (ghost_map_elem_persist with "Hdead") as "Hdead".
    iModIntro. rewrite /object_store /retired. iFrame. iPureIntro.
    split; first by apply heap_retire.
    intros y Hy. destruct (Hlive y Hy) as [v Hv]. exists v.
    rewrite /object_at lookup_insert_ne //; congruence.
  Qed.

  Lemma retired_absent γ h roots x :
    object_store γ h roots -∗ retired γ x -∗ ⌜h !! x = Some None /\ ~ live h x⌝.
  Proof.
    iIntros "(_ & _ & Hmap & _) Hdead".
    iDestruct (ghost_map_lookup with "Hmap Hdead") as %Hnone.
    iPureIntro. split; first done. intros [d Hd]. rewrite /object_at Hnone in Hd. discriminate.
  Qed.

  Lemma retired_not_rooted γ h roots x :
    object_store γ h roots -∗ retired γ x -∗ root γ x -∗ False.
  Proof.
    iIntros "Hstore Hdead Hx". iDestruct (retired_absent with "Hstore Hdead") as %[_ Hnone].
    iDestruct (root_live with "Hstore Hx") as %Hx. done.
  Qed.
  Lemma store_closed γ h roots :
    object_store γ h roots -∗ ⌜heap_closed h⌝.
  Proof. iIntros "[%Hh _]". done. Qed.

  Lemma root_tuple_item γ h roots x q d items i y :
    kind d = TupleItems items -> items !! (i : nat) = Some y ->
    object_store γ h roots -∗ object_fact γ x q d ==∗
    object_store γ h (roots ⊎ {[+ y +]}) ∗ object_fact γ x q d ∗ root γ y.
  Proof.
    iIntros (Htuple Hi) "Hstore Hd".
    iDestruct (store_closed with "Hstore") as %Hh.
    iDestruct (object_lookup with "Hstore Hd") as %Hx.
    iFrame "Hd". iApply (root_acquire with "Hstore").
    eapply tuple_item_live; eassumption.
  Qed.

  Lemma root_attribute γ h roots x q d key y :
    attributes d !! key = Some y ->
    object_store γ h roots -∗ object_fact γ x q d ==∗
    object_store γ h (roots ⊎ {[+ y +]}) ∗ object_fact γ x q d ∗ root γ y.
  Proof.
    iIntros (Hkey) "Hstore Hd".
    iDestruct (store_closed with "Hstore") as %Hh.
    iDestruct (object_lookup with "Hstore Hd") as %Hx.
    iFrame "Hd". iApply (root_acquire with "Hstore").
    eapply attribute_live; eassumption.
  Qed.

  (* Promoting the selected element before releasing the tuple keeps the
     element usable even when the tuple was its only incoming edge. *)
  Lemma retain_item_retire_tuple γ h roots x d items i y :
    kind d = TupleItems items -> items !! (i : nat) = Some y ->
    x <> y -> x ∉ roots -> no_incoming h x ->
    object_store γ h roots -∗ object_fact γ x 1 d ==∗
    object_store γ (<[x := None]> h) (roots ⊎ {[+ y +]}) ∗
    retired γ x ∗ root γ y ∗ ⌜live (<[x := None]> h) y⌝.
  Proof.
    iIntros (Htuple Hi Hne Hfree Hedges) "Hstore Hd".
    iMod (root_tuple_item _ _ _ _ _ _ _ i y Htuple Hi with "Hstore Hd")
      as "(Hstore & Hd & Hy)".
    iMod (object_retire with "Hstore Hd") as "[Hstore Hdead]".
    - rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. tauto.
    - done.
    - iDestruct (root_live with "Hstore Hy") as %Hy.
      iModIntro. by iFrame.
  Qed.
End Ownership.
