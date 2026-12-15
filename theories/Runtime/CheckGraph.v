From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Tracing.

(* A finite snapshot can be checked by computation before introducing
   its Iris resources. Retired identities are allowed, but every strong
   edge must still point to a live object, and class edges to classes. *)
Section Check.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x : Id) (d : object_record Id).

  Definition check_live h x :=
    match h !! x with Some (Some _) => true | _ => false end.

  Definition check_class h x :=
    match h !! x with
    | Some (Some d) => match kind d with ClassBases _ => true | _ => false end
    | _ => false
    end.

  Lemma check_live_exact h x : check_live h x = true <-> live h x.
  Proof.
    rewrite /check_live /live /object_at. destruct (h !! x) as [[d|]|]; naive_solver.
  Qed.

  Lemma check_class_exact h x : check_class h x = true <-> is_class h x.
  Proof.
    rewrite /check_class /is_class /object_at. destruct (h !! x) as [[d|]|]; try (split; [discriminate|by intros (v & bases & Hb & _)]).
    split.
    - destruct (kind d) eqn:Hkind; try discriminate. by eauto.
    - intros (v & bases & [= <-] & Hkind). by rewrite Hkind.
  Qed.

  Definition check_roots h := forallb (check_live h).
  Lemma check_roots_exact h xs : check_roots h xs = true <-> Forall (live h) xs.
  Proof.
    rewrite /check_roots forallb_forall Forall_forall. split; intros Hall x Hx.
    - apply check_live_exact, Hall. by rewrite list_elem_of_In in Hx.
    - apply check_live_exact, Hall. by rewrite list_elem_of_In.
  Qed.

  Definition inspect_classes d :=
    class_id d :: match kind d with ClassBases bases => bases | _ => [] end.
  Lemma inspect_classes_exact d x : x ∈ inspect_classes d <-> class_edge d x.
  Proof.
    rewrite /inspect_classes elem_of_cons /class_edge.
    destruct (kind d); rewrite ?elem_of_nil; naive_solver.
  Qed.

  Definition check_record h d :=
    check_roots h (elements (children d)) && forallb (check_class h) (inspect_classes d).

  Lemma check_record_exact h d : check_record h d = true <-> record_valid h d.
  Proof.
    rewrite /check_record andb_true_iff check_roots_exact Forall_forall forallb_forall.
    split; intros [Hc Hs]; split.
    - intros x Hx. by apply Hc, elem_of_elements, children_exact.
    - intros x Hx. apply check_class_exact, Hs. by apply list_elem_of_In, inspect_classes_exact.
    - intros x Hx. by apply Hc, children_exact, elem_of_elements.
    - intros x Hx. by apply check_class_exact, Hs, inspect_classes_exact, list_elem_of_In.
  Qed.

  Definition check_closed h :=
    forallb (λ entry, check_record h entry.2) (map_to_list (records h)).

  Lemma check_closed_exact h : check_closed h = true <-> heap_closed h.
  Proof.
    rewrite /check_closed forallb_forall. split.
    - intros Hall x d Hd. apply check_record_exact, (Hall (x,d)).
      apply list_elem_of_In, elem_of_map_to_list. by rewrite /records lookup_omap Hd.
    - intros Hall [x d] Hin. apply list_elem_of_In, elem_of_map_to_list in Hin.
      rewrite /records lookup_omap in Hin. apply check_record_exact, (Hall x).
      rewrite /object_at. destruct (h !! x) as [[v|]|] eqn:Hv; rewrite Hv in Hin; simpl in *; congruence.
  Qed.
End Check.
