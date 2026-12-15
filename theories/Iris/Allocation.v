From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.

(* Allocation of fully initialized objects. An implementation performing
   construction in stages can hide the intermediate state until publication. *)
Definition initial_record {Id} (c : Id) (k : object_kind Id) :=
  ObjectRecord c k ∅ [].

Section Validity.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x c : Id).

  Definition initial_edges h (k : object_kind Id) :=
    match k with
    | Ordinary => True
    | TupleItems items => forall y, y ∈ items -> live h y
    | ClassBases bases => forall b, b ∈ bases -> is_class h b
    end.

  Lemma initial_record_valid h c k :
    is_class h c -> initial_edges h k -> record_valid h (initial_record c k).
  Proof.
    intros Hclass Hedges.
    assert (Hclasses : forall y, class_edge (initial_record c k) y -> is_class h y).
    { intros y [<-|Hb]; first done. destruct k; simpl in *; auto; contradiction. }
    split; last exact Hclasses.
    intros y [Hc|[(key & Hkey)|[Hextra|Hitems]]].
    - by apply live_class, Hclasses.
    - simpl in Hkey. rewrite lookup_empty in Hkey. discriminate.
    - by inversion Hextra.
    - destruct k; simpl in *; auto; contradiction.
  Qed.

  Lemma fresh_class_preserved h x (d : object_record Id) c :
    h !! x = None -> is_class h c -> is_class (<[x := Some d]> h) c.
  Proof.
    intros Hfresh (cls & bases & Hc & Hkind). exists cls, bases. split; last done.
    unfold object_at in *. have Hne : x <> c by intros ->; congruence.
    by rewrite lookup_insert_ne.
  Qed.

  Lemma fresh_no_incoming h x (d : object_record Id) :
    heap_closed h -> h !! x = None -> no_incoming (<[x := Some d]> h) x.
  Proof.
    intros Hclosed Hfresh y d' Hne Hy Hedge.
    have Hxy : x <> y by congruence.
    rewrite /object_at lookup_insert_ne // in Hy.
    destruct (proj1 (Hclosed y d' Hy) x Hedge) as [v Hv].
    unfold object_at in Hv. congruence.
  Qed.
End Validity.

Section Allocation.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (h : object_heap Id) (x c : Id).

  (* A self-classed metaclass is a closed one-object graph. Other
     initial graphs can instead be built using object_allocate. *)
  Lemma new_interpreter_class c :
    let d := initial_record c (ClassBases []) in
    ⊢ |==> ∃ γ, object_store γ (<[c := Some d]> ∅) ∅ ∗ object_fact γ c 1 d.
  Proof.
    intros d. iMod new_interpreter as (γ) "Hs".
    iExists γ. iApply (object_allocate with "Hs"); first done.
    apply initial_record_valid.
    - exists d, []. split; last done. by rewrite /object_at lookup_insert_eq.
    - intros y. by rewrite elem_of_nil.
  Qed.

  Lemma allocate_initialized γ h roots x c k :
    h !! x = None -> is_class h c -> initial_edges h k ->
    object_store γ h roots ==∗
    object_store γ (<[x := Some (initial_record c k)]> h) roots ∗
    object_fact γ x 1 (initial_record c k).
  Proof.
    iIntros (Hfresh Hc Hedges) "Hs".
    iApply (object_allocate with "Hs"); first done.
    eapply record_valid_mono; [apply live_insert|by intros y; apply fresh_class_preserved|].
    by apply initial_record_valid.
  Qed.

  Lemma initial_class_fact γ h roots x c bases q :
    object_store γ h roots -∗ object_fact γ x q (initial_record c (ClassBases bases)) -∗
    ⌜is_class h x⌝.
  Proof.
    iIntros "Hs Hd". iDestruct (object_lookup with "Hs Hd") as %Hx.
    iPureIntro. exists (initial_record c (ClassBases bases)), bases. done.
  Qed.

  (* Indexing a temporary tuple can produce an independently owned alias.
     Freshness discharges both the root and incoming-edge side conditions
     required to retire the tuple after the lookup. *)
  Lemma temporary_tuple_lookup γ h roots x c (items : list Id) (index : nat) y :
    h !! x = None -> is_class h c ->
    (forall item, item ∈ items -> live h item) -> items !! index = Some y ->
    object_store γ h roots ==∗
    object_store γ (<[x := None]> h) (roots ⊎ {[+ y +]}) ∗ retired γ x ∗ root γ y.
  Proof.
    iIntros (Hfresh Hc Hitems Hi) "Hs".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iAssert ⌜x ∉ roots⌝%I as %Hfree.
    { iDestruct "Hs" as "(_ & %Hlive & _)". iPureIntro. intros Hx.
      destruct (Hlive _ Hx) as [v Hv]. unfold object_at in Hv. congruence. }
    have Hne : x <> y.
    { intros ->. destruct (Hitems y (list_elem_of_lookup_2 _ _ _ Hi)) as [v Hv].
      unfold object_at in Hv. congruence. }
    iMod (allocate_initialized _ _ _ x c (TupleItems items) Hfresh Hc Hitems with "Hs")
      as "[Hs Hd]".
    iMod (retain_item_retire_tuple _ _ _ _ (initial_record c (TupleItems items))
      items index y eq_refl Hi Hne Hfree
      (fresh_no_incoming _ _ _ Hclosed Hfresh) with "Hs Hd") as "(Hs & $ & $ & _)".
    iEval (rewrite insert_insert_eq) in "Hs". by iModIntro.
  Qed.
End Allocation.

(* A closed example starting from no resources. IDs 0, 1 and 2 are a
   metaclass, a base class and a tuple class. ID 3 is an ordinary instance.
   The temporary tuple at ID 4 holds that instance in its first slot. *)
Example bootstrap_tuple_lookup `{!objectsG Σ nat} :
  ⊢ |==> ∃ γ (h : object_heap nat) roots,
    object_store γ h roots ∗ object_fact γ 0 1 (initial_record 0 (ClassBases [])) ∗
    object_fact γ 1 1 (initial_record 0 (ClassBases [])) ∗
    object_fact γ 2 1 (initial_record 0 (ClassBases [1])) ∗
    object_fact γ 3 1 (initial_record 1 Ordinary) ∗
    retired γ 4 ∗ root γ 3 ∗ root γ 3 ∗ ⌜live h 3⌝ ∗ ⌜2 ≤ multiplicity 3 roots⌝.
Proof.
  iMod (new_interpreter_class 0) as (γ) "[Hs Hmeta]".
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta.
  iMod (allocate_initialized _ _ _ 1 0 (ClassBases []) with "Hs") as "[Hs Hbase]".
  { done. }
  { exact Hmeta. }
  { intros x. by rewrite elem_of_nil. }
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta'.
  iDestruct (initial_class_fact with "Hs Hbase") as %Hbase.
  iMod (allocate_initialized _ _ _ 2 0 (ClassBases [1]) with "Hs") as "[Hs Htuple]".
  { done. }
  { exact Hmeta'. }
  { intros x. rewrite elem_of_cons elem_of_nil. by intros [-> | []]. }
  iDestruct (initial_class_fact with "Hs Hbase") as %Hbase'.
  iMod (allocate_initialized _ _ _ 3 1 Ordinary with "Hs") as "[Hs Hitem]".
  { done. }
  { exact Hbase'. }
  { done. }
  iDestruct (initial_class_fact with "Hs Htuple") as %Htuple.
  iDestruct (object_lookup with "Hs Hitem") as %Hitem.
  iMod (root_acquire _ _ _ 3 with "Hs") as "[Hs Hfirst]".
  { by eexists. }
  iMod (temporary_tuple_lookup _ _ _ 4 2 [3] 0 3 with "Hs") as "(Hs & Hretired & Hsecond)".
  { done. }
  { exact Htuple. }
  { intros x. rewrite elem_of_cons elem_of_nil. intros [-> | []]. by eexists. }
  { done. }
  iDestruct (root_live with "Hs Hsecond") as %Hy.
  iDestruct (aliases_count with "Hs Hfirst Hsecond") as %Haliases.
  iModIntro. iExists γ, _, _. by iFrame.
Qed.
