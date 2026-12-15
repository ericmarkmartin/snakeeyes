From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Collection Result Weakrefs.

(* A registry remembers the target's identity even after it retires.
   It adds no graph edge. An optional callback, in contrast, belongs to
   the weak reference's strong edges until it is detached. *)
Definition weak_link Id := (weak_kind * Id)%type.
Definition weak_record {Id} (cls : Id) (listener : option Id) :=
  ObjectRecord cls Ordinary ∅ (match listener with None => [] | Some cb => [cb] end).

Record weak_world (Id : Type) `{Countable Id} := WeakWorld {
  weak_heap : object_heap Id;
  links : gmap Id (weak_link Id)
}.
Arguments weak_world _ {_ _}.
Arguments WeakWorld {Id _ _} _ _.
Arguments weak_heap {Id _ _} _.
Arguments links {Id _ _} _.

Section Graph.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (w : weak_world Id) (ref obj cls : Id)
    (listener : option Id) (k : weak_kind).

  Definition weak_target h obj :=
    match h !! obj with Some (Some _) => Some obj | _ => None end.

  Definition inspect_weak w ref :=
    match links w !! ref, weak_heap w !! ref with
    | Some (k, obj), Some (Some d) =>
        Some (WeakEntry k (weak_target (weak_heap w) obj) (hd_error (extra_edges d)))
    | _, _ => None
    end.

  Definition register_weak w ref cls k obj listener :=
    WeakWorld (<[ref := Some (weak_record cls listener)]> (weak_heap w))
      (<[ref := (k, obj)]> (links w)).

  Definition remove_listener w ref cls :=
    WeakWorld (<[ref := Some (weak_record cls None)]> (weak_heap w)) (links w).

  Lemma weak_target_exact h obj x :
    weak_target h obj = Some x <-> obj = x /\ live h obj.
  Proof.
    unfold weak_target, live, object_at. destruct (h !! obj) as [[d|]|]; naive_solver.
  Qed.

  Lemma inspect_known w ref k obj d :
    links w !! ref = Some (k, obj) -> object_at (weak_heap w) ref d ->
    inspect_weak w ref = Some (WeakEntry k (weak_target (weak_heap w) obj)
      (hd_error (extra_edges d))).
  Proof. rewrite /object_at /inspect_weak. by intros -> ->. Qed.

  Lemma inspected_live w ref info obj :
    inspect_weak w ref = Some info -> target info = Some obj -> live (weak_heap w) obj.
  Proof.
    rewrite /inspect_weak. destruct (links w !! ref) as [[k y]|]; last discriminate.
    destruct (weak_heap w !! ref) as [[d|]|]; try discriminate.
    intros [= <-] Htarget. apply weak_target_exact in Htarget as [-> Hlive]. done.
  Qed.

  Lemma registered_view w ref cls k obj listener :
    live (weak_heap w) obj ->
    inspect_weak (register_weak w ref cls k obj listener) ref =
      Some (WeakEntry k (Some obj) listener).
  Proof.
    intros Hlive. rewrite /inspect_weak /register_weak /= !lookup_insert_eq.
    have Htarget : weak_target (<[ref := Some (weak_record cls listener)]> (weak_heap w)) obj
      = Some obj by apply weak_target_exact; split; [done|by apply live_insert].
    rewrite Htarget. by destruct listener.
  Qed.

  Lemma weak_edges cls listener obj :
    strong_edge (weak_record cls listener) obj <-> cls = obj \/ listener = Some obj.
  Proof.
    rewrite /strong_edge /class_edge /=.
    destruct listener; simpl; rewrite ?elem_of_cons ?elem_of_nil;
      split; intros Hedges; try naive_solver;
      destruct Hedges as [[Hcls|[]]|[(key & Hbad)|[Hedge|[]]]]; try naive_solver;
      rewrite lookup_empty in Hbad; discriminate.
  Qed.

  Lemma listener_keeps_target h ref obj cls :
    ref ≠ obj -> object_at h ref (weak_record cls (Some obj)) -> ~no_incoming h obj.
  Proof.
    intros Hne Href Hfree. apply (Hfree ref _ Hne Href). apply weak_edges. by right.
  Qed.

  Lemma weak_record_valid h cls listener :
    is_class h cls -> (forall cb, listener = Some cb -> live h cb) ->
    record_valid h (weak_record cls listener).
  Proof.
    intros Hclass Hcb. split.
    - intros y Hy. apply weak_edges in Hy as [<-|Hlistener].
      + by apply live_class.
      + by apply Hcb.
    - intros y [<-|Hbad]; [done|contradiction].
  Qed.

  Lemma removed_listener_closed h ref cls cb :
    heap_closed h -> object_at h ref (weak_record cls (Some cb)) ->
    heap_closed (<[ref := Some (weak_record cls None)]> h).
  Proof.
    intros Hclosed Href.
    assert (Hclasses : forall x, is_class h x ->
      is_class (<[ref := Some (weak_record cls None)]> h) x).
    { intros x (d & bases & Hx & Hb). destruct (decide (ref = x)) as [->|Hne].
      - unfold object_at in *. have Hd : d = weak_record cls (Some cb) by congruence.
        subst d. discriminate.
      - exists d, bases. split; last done. by rewrite /object_at lookup_insert_ne. }
    intros x d Hx. eapply record_valid_mono; [apply live_insert|exact Hclasses|].
    destruct (decide (ref = x)) as [->|Hne].
    - rewrite /object_at lookup_insert_eq in Hx. injection Hx as <-.
      apply weak_record_valid; last by intros ? [=].
      exact (class_of_live _ _ _ Hclosed Href).
    - rewrite /object_at lookup_insert_ne // in Hx. by apply Hclosed in Hx.
  Qed.
End Graph.

Record weak_hooks (Id E : Type) `{Countable Id} := {
  weak_class : weak_kind -> Id;
  none_id : Id;
  supports_weak : weak_world Id -> Id -> Prop;
  is_callable : weak_world Id -> Id -> Prop;
  on_create_error : weak_kind -> Id -> option Id -> weak_world Id -> E -> weak_world Id -> Prop;
  on_invalid_weak : weak_getter -> Id -> weak_world Id -> E -> weak_world Id -> Prop
}.
Arguments weak_hooks _ _ {_ _}.
Arguments weak_class {Id E _ _} _.
Arguments none_id {Id E _ _} _.
Arguments supports_weak {Id E _ _} _.
Arguments is_callable {Id E _ _} _.
Arguments on_create_error {Id E _ _} _.
Arguments on_invalid_weak {Id E _ _} _.

Section Operations.
  Context `{Countable Id} {E : Type}.
  Variable hooks : weak_hooks Id E.
  Implicit Types (w : weak_world Id) (ref obj : Id).

  Definition weak_creation k obj listener w (out : api_result Id E) after :=
    match out with
    | Raised e => on_create_error hooks k obj listener w e after
    | Returned ref =>
       (weak_heap w !! ref = None /\ links w !! ref = None /\
        is_class (weak_heap w) (weak_class hooks k) /\ live (weak_heap w) obj /\
        (forall cb, listener = Some cb -> live (weak_heap w) cb) /\
        after = register_weak w ref (weak_class hooks k) k obj listener) \/
       (listener = None /\ inspect_weak w ref = Some (WeakEntry k (Some obj) None) /\ after = w)
    end.

  Definition stored_weak : weak_model (weak_world Id) Id E :=
    {| py_none := none_id hooks; weakly_referenceable := supports_weak hooks;
       callable := is_callable hooks; weak_view := inspect_weak;
       get_or_create := weak_creation; invalid_weakref := on_invalid_weak hooks |}.

  Lemma allocation_result k obj listener w ref :
    weak_heap w !! ref = None -> links w !! ref = None ->
    is_class (weak_heap w) (weak_class hooks k) -> live (weak_heap w) obj ->
    (forall cb, listener = Some cb -> live (weak_heap w) cb) -> supports_weak hooks w obj ->
    make_weak stored_weak k obj listener w (Returned ref)
      (register_weak w ref (weak_class hooks k) k obj listener).
  Proof.
    intros Hfresh Hentry Hclass Hlive Hcb Hsupport. split; first by left.
    split; first done. by apply registered_view.
  Qed.

  Lemma reuse_result k obj w ref :
    supports_weak hooks w obj -> inspect_weak w ref = Some (WeakEntry k (Some obj) None) ->
    make_weak stored_weak k obj None w (Returned ref) w.
  Proof. intros Hsupported Href. split; first by right. done. Qed.

  Lemma detached_if_dead w obj :
    ~live (weak_heap w) obj -> detached stored_weak obj w.
  Proof.
    intros Hdead ref info Href Htarget. apply Hdead. exact (inspected_live w ref info obj Href Htarget).
  Qed.

  Lemma retire_detaches w group obj d :
    group !! obj = Some d ->
    detached stored_weak obj (WeakWorld (retire_group (weak_heap w) group) (links w)).
  Proof.
    intros Hmember. apply detached_if_dead. intros [v Hv].
    rewrite /object_at /= (group_member_retired _ _ _ _ Hmember) in Hv. discriminate.
  Qed.

  Lemma linked_read k obj w ref op :
    links w !! ref = Some (k, obj) -> live (weak_heap w) ref ->
    read_weak stored_weak op ref w (Returned (weak_target (weak_heap w) obj)) w.
  Proof.
    intros Hlink [d Href]. by rewrite /read_weak /= (inspect_known _ _ _ _ _ Hlink Href).
  Qed.
End Operations.
