From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Objects ObjectTable DescriptorDefs
  MemberType Members.

(* Object-valued instance fields are keyed by their logical offsets.
   Missing entries denote null. Distinct fields can point to the same
   object, and their retained references count separately. *)
Record instance_fields (Id : Type) := InstanceFields {
  header : object_record Id;
  cells : gmap Z Id
}.
Arguments InstanceFields {Id} _ _.
Arguments cells {Id} _.
Arguments header {Id} _.

Section Storage.
  Context `{Countable Id}.
  Local Notation W := (table_world Id (instance_fields Id)).
  Implicit Types (row : instance_fields Id) (x y : Id) (w : W).

  Definition describe row :=
    let h := header row in
    ObjectRecord (class_id h) (kind h) (attributes h)
      ((snd <$> map_to_list (cells row)) ++ extra_edges h).

  Definition update row offset value :=
    InstanceFields (header row) (partial_alter (fun _ => value) offset (cells row)).

  Lemma updated row off value : cells (update row off value) !! off = value.
  Proof. by rewrite /update /= lookup_partial_alter_eq. Qed.

  Lemma preserves_other row off value i :
    off <> i -> cells (update row off value) !! i = cells row !! i.
  Proof. intros Hne. by rewrite /update /= lookup_partial_alter_ne. Qed.

  Lemma edges row y :
    strong_edge (describe row) y <->
    strong_edge (header row) y \/ exists i, cells row !! i = Some y.
  Proof.
    have Hmembers : y ∈ (snd <$> map_to_list (cells row)) <-> exists i, cells row !! i = Some y.
    { rewrite list_elem_of_fmap. split.
      - intros [[i z] [Heq Hin]]. simpl in Heq. subst z. exists i. by apply elem_of_map_to_list.
      - intros [i Hi]. exists (i,y). split; first done. by apply elem_of_map_to_list. }
    rewrite /strong_edge /class_edge /describe /= elem_of_app Hmembers. tauto.
  Qed.

  Lemma cell_edge row off y :
    cells row !! off = Some y -> strong_edge (describe row) y.
  Proof. intros Hy. apply edges. right. by exists off. Qed.

  Lemma updated_valid h row off value :
    record_valid h (describe row) -> (forall y, value = Some y -> live h y) ->
    record_valid h (describe (update row off value)).
  Proof.
    intros [Hedges Htype] Hnew. split; last exact Htype.
    intros y Hy. apply edges in Hy as [Hheader|[i Hi]].
    - apply Hedges, edges. by left.
    - destruct (decide (off = i)) as [->|Hne].
      + rewrite updated in Hi. by apply Hnew.
      + rewrite preserves_other // in Hi. by eapply Hedges, cell_edge.
  Qed.

  Context {D E : Type}.
  Variable m : member_model W Id Id D E.

  Record representation := {
    field_view : forall w x row d strict, layout d = Reference strict -> rows w !! x = Some row ->
      view m w x d = Some (ObjectField (cells row !! member_offset d));
    field_store : forall w x row d strict v, layout d = Reference strict -> rows w !! x = Some row ->
      (forall y, v = Some y -> live (table_heap w) y) ->
      write m x d (ObjectField v) None w
        (install_row describe w x (update row (member_offset d) v))
  }.

  Definition writable d strict old (value : option Id) :=
    relative d = false /\ read_only d = false /\ layout d = Reference strict /\
    (strict = true -> value = None -> is_Some (old : option Id)).

  Definition finish (old : option Id) w after :=
    match old with Some y => release m y None w after | None => after = w end.

  Lemma stored_reference w x row d strict value :
    let old := cells row !! member_offset d in
    let mid := install_row describe w x (update row (member_offset d) value) in
    representation -> rows w !! x = Some row -> writable d strict old value ->
    (forall y, value = Some y -> live (table_heap w) y) ->
    view m mid x d = Some (ObjectField value) /\
    forall after, finish old mid after -> set m x d value w (Returned tt) after.
  Proof.
    intros old mid [Hview Hstore] Hrow (Hrel & Hro & Hkind & Hok) Hlive.
    have Hafter : view m mid x d = Some (ObjectField value).
    { have Hrow' : rows mid !! x = Some (update row (member_offset d) value)
        by rewrite /mid /= lookup_insert_eq.
      exact (eq_trans (Hview mid x _ d strict Hkind Hrow')
        (f_equal (fun v => Some (ObjectField v)) (updated _ _ _))). }
    have Hsave : save m x d (ObjectField value) w (Returned tt) mid.
    { split; first done. split; first by rewrite Hkind.
      split; last done. exact (Hstore _ _ _ _ _ _ Hkind Hrow Hlive). }
    split; first done. intros after Hfinal.
    have Hbefore := Hview _ _ _ _ _ Hkind Hrow. fold old in Hbefore.
    rewrite /set Hrel Hro. destruct value; rewrite /assign Hkind /replace;
      exists old; split; try exact Hbefore.
    all: rewrite ?Hkind; destruct old as [y|]; simpl in *; destruct strict;
         try (by exists mid); try (by subst after).
    by destruct (Hok eq_refl eq_refl) as [? [=]].
  Qed.
End Storage.
