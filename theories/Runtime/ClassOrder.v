From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes C3.

(* Evidence for a class using the default MRO algorithm. A table returns
   the effective suffix after each class, as in Attributes.class_field.
   Parent suffixes can have been selected by a metaclass. *)
Section Graph.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (table : Id -> list Id) (c x : Id)
    (order bases : list Id) (d : object_record Id) (key : list Z).

  Definition declared_bases h c bases :=
    exists d, object_at h c d /\ kind d = ClassBases bases.

  Definition parent_orders h table bases :=
    forall b, b ∈ bases -> Forall (is_class h) (b :: table b).

  Record default_order h table c bases : Prop := DefaultOrder {
    order_declaration : declared_bases h c bases;
    order_computed : c3_tail table bases = Some (table c);
    order_classes : Forall (is_class h) (c :: table c);
    order_unique : NoDup (c :: table c)
  }.
  Arguments order_declaration {_ _ _ _} _.
  Arguments order_computed {_ _ _ _} _.
  Arguments order_classes {_ _ _ _} _.
  Arguments order_unique {_ _ _ _} _.

  Definition install_order table c order :=
    λ x, if bool_decide (x = c) then order else table x.

  Lemma installed_here table c order : install_order table c order c = order.
  Proof. by rewrite /install_order bool_decide_true. Qed.

  Lemma installed_elsewhere table c order x :
    x ≠ c -> install_order table c order x = table x.
  Proof. intros Hne. by rewrite /install_order bool_decide_false. Qed.

  Lemma base_is_class h table bases b :
    parent_orders h table bases -> b ∈ bases -> is_class h b.
  Proof.
    intros Hparents Hb. specialize (Hparents b Hb). by apply Forall_cons in Hparents as [Hb' _].
  Qed.

  Lemma merged_classes h table bases order :
    parent_orders h table bases -> c3_tail table bases = Some order ->
    Forall (is_class h) order.
  Proof.
    intros Hparents Hmerge. apply Forall_forall. intros b Hb.
    apply (c3_members _ _ _ _ Hmerge) in Hb as (p & Hp & Hb).
    specialize (Hparents _ Hp). by apply Forall_forall with (x:=b) in Hparents.
  Qed.

  Lemma fresh_excludes_class h x c :
    h !! x = None -> is_class h c -> c ≠ x.
  Proof.
    intros Hfresh (d & bases & Hc & _) ->. unfold object_at in Hc. congruence.
  Qed.

  Lemma old_class_insert h x d c :
    h !! x = None -> is_class h c -> is_class (<[x := Some d]> h) c.
  Proof.
    intros Hfresh Hclass. have Hne := fresh_excludes_class _ _ _ Hfresh Hclass.
    destruct Hclass as (r & bases & Hr & Hkind).
    exists r, bases. split; last done. by rewrite /object_at lookup_insert_ne.
  Qed.

  Lemma compute_fresh_class h table c d bases order :
    h !! c = None -> kind d = ClassBases bases ->
    parent_orders h table bases -> c3_tail table bases = Some order ->
    default_order (<[c := Some d]> h) (install_order table c order) c bases.
  Proof.
    intros Hfresh Hkind Hparents Hmerge.
    have Hclasses := merged_classes _ _ _ _ Hparents Hmerge.
    have Hfresh_class : object_at (<[c := Some d]> h) c d by rewrite /object_at lookup_insert_eq.
    constructor.
    - by exists d.
    - rewrite installed_here. rewrite -(c3_tail_agree table (install_order table c order) bases);
        last done.
      intros b Hb. symmetry. apply installed_elsewhere.
      eapply fresh_excludes_class; [exact Hfresh|by eapply base_is_class].
    - rewrite installed_here. constructor; first by exists d, bases.
      apply Forall_forall. intros b Hb. apply old_class_insert; first done.
      by apply Forall_forall with (x:=b) in Hclasses.
    - rewrite installed_here. constructor; last exact (proj1 (proj1 (c3_sound _ _ Hmerge))).
      intros Hc. apply Forall_forall with (x:=c) in Hclasses; last done.
      exact (fresh_excludes_class _ _ _ Hfresh Hclasses eq_refl).
  Qed.

  Lemma inherited_classes h table c bases :
    default_order h table c bases -> parent_orders h table bases.
  Proof.
    intros Horder b Hb. have Hclasses := order_classes Horder.
    apply Forall_cons in Hclasses as [_ Hclasses].
    apply Forall_forall. intros y Hy. apply Forall_forall with (x:=y) in Hclasses; first done.
    eapply elem_of_sublist; [exact Hy|exact (c3_preserves_parent _ _ _ _ (order_computed Horder) Hb)].
  Qed.

  (* The same class snapshot remains valid after extending the heap if
     its declaration and all existing class orders are preserved. *)
  Lemma order_frame h h' table table' c bases :
    default_order h table c bases -> declared_bases h' c bases ->
    (forall b, is_class h b -> is_class h' b /\ table' b = table b) ->
    default_order h' table' c bases.
  Proof.
    intros Horder Hdecl Hkeep. have Hclasses := order_classes Horder.
    have Hparents := inherited_classes _ _ _ _ Horder.
    have Hc : is_class h c by apply Forall_cons in Hclasses as [Hc _].
    constructor; first done.
    - rewrite (proj2 (Hkeep c Hc)) (c3_tail_agree table' table bases);
        last exact (order_computed Horder).
      intros b Hb. apply Hkeep. by eapply base_is_class.
    - rewrite (proj2 (Hkeep c Hc)). apply Forall_forall. intros b Hb.
      apply Hkeep. by apply Forall_forall with (x:=b) in Hclasses.
    - rewrite (proj2 (Hkeep c Hc)). exact (order_unique Horder).
  Qed.

  Lemma fresh_declaration h c bases x d :
    h !! x = None -> declared_bases h c bases -> declared_bases (<[x := Some d]> h) c bases.
  Proof.
    intros Hfresh (r & Hr & Hkind). exists r. split; last done.
    have Hne : x ≠ c by intros ->; unfold object_at in Hr; congruence.
    by rewrite /object_at lookup_insert_ne.
  Qed.

  Lemma insert_preserves_order h table c bases x d :
    h !! x = None -> default_order h table c bases ->
    default_order (<[x := Some d]> h) table c bases.
  Proof.
    intros Hfresh Horder. eapply order_frame; first exact Horder.
    - apply fresh_declaration; [done|exact (order_declaration Horder)].
    - intros b Hb. split; [by apply old_class_insert|done].
  Qed.

  Lemma publish_preserves_order h table c bases x d order :
    h !! x = None -> default_order h table c bases ->
    default_order (<[x := Some d]> h) (install_order table x order) c bases.
  Proof.
    intros Hfresh Horder. eapply order_frame; first exact Horder.
    - apply fresh_declaration; [done|exact (order_declaration Horder)].
    - intros b Hb. split; [by apply old_class_insert|].
      apply installed_elsewhere. by eapply fresh_excludes_class.
  Qed.

  Lemma first_field_after h (prefix rest : list Id) c key value :
    Forall (λ b, field_at h b key = None) prefix -> field_at h c key = Some value ->
    first_field h (prefix ++ c :: rest) key = Some value.
  Proof.
    intros Hprefix Hfield. induction Hprefix as [|b before Hnone Hbefore IH]; simpl.
    - by rewrite Hfield.
    - by rewrite Hnone.
  Qed.

  Lemma c3_inherited_field h table c bases x d before b after key value :
    default_order h table c bases -> object_at h x d -> class_id d = c ->
    c3_tail table bases = Some (before ++ b :: after) ->
    Forall (λ y, field_at h y key = None) (c :: before) ->
    field_at h b key = Some value -> class_field h table x key = Some value.
  Proof.
    intros Horder Hx Hclass Hmerge Hprefix Hfield.
    rewrite (order_computed Horder) in Hmerge. injection Hmerge as Hmerge.
    unfold object_at in Hx. rewrite /class_field Hx Hclass Hmerge.
    exact (first_field_after _ _ _ _ _ _ Hprefix Hfield).
  Qed.
End Graph.

Arguments order_declaration {Id _ _ h table c bases} _.
Arguments order_computed {Id _ _ h table c bases} _.
Arguments order_classes {Id _ _ h table c bases} _.
Arguments order_unique {Id _ _ h table c bases} _.
