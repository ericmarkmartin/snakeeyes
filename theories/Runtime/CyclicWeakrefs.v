From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list gmultiset.
From SnakeEyes.Runtime Require Import Objects Result Weakrefs WeakStorage Collection Tracing.

(* Before finalization even a live object can have disconnected weak
   references. The set is indexed by reference identity, so a later
   reference to a resurrected object can be live. *)
Record cyclic_weak (Id : Type) `{Countable Id} := CyclicWeak {
  underlying : weak_world Id;
  disconnected : gset Id
}.
Arguments cyclic_weak _ {_ _}.
Arguments CyclicWeak {Id _ _} _ _.
Arguments underlying {Id _ _} _.
Arguments disconnected {Id _ _} _.

Section Clearing.
  Context `{Countable Id}.
  Implicit Types (w : cyclic_weak Id) (ref obj cb : Id) (group : gset Id).

  Definition cyclic_heap w := weak_heap (underlying w).
  Definition registry w := links (underlying w).

  Definition visible_target w ref obj :=
    if bool_decide (ref ∈ disconnected w) then None else weak_target (cyclic_heap w) obj.

  Definition inspect_cyclic w ref :=
    match registry w !! ref, cyclic_heap w !! ref with
    | Some (k, obj), Some (Some d) =>
        Some (WeakEntry k (visible_target w ref obj) (hd_error (extra_edges d)))
    | _, _ => None
    end.

  Definition replace_heap w h := CyclicWeak (WeakWorld h (registry w)) (disconnected w).

  Definition affected w group :=
    dom (filter (λ item, item.1 ∈ group \/ item.2.2 ∈ group) (registry w)).

  Definition disconnect w group :=
    CyclicWeak (underlying w) (disconnected w ∪ affected w group).

  Definition garbage w roots := dom (candidates (cyclic_heap w) roots).

  Lemma affected_link w group ref k obj :
    registry w !! ref = Some (k, obj) ->
    ref ∈ affected w group <-> ref ∈ group \/ obj ∈ group.
  Proof.
    intros Hlink. rewrite /affected elem_of_dom. split.
    - intros [p Hp]. apply map_lookup_filter_Some in Hp as [Hp Hgroup].
      rewrite Hlink in Hp. by injection Hp as <-.
    - intros Hgroup. exists (k,obj). by apply map_lookup_filter_Some.
  Qed.

  Lemma disconnected_valid w group :
    disconnected w ⊆ dom (registry w) ->
    disconnected (disconnect w group) ⊆ dom (registry w).
  Proof.
    intros Hclosed ref. rewrite /disconnect /= elem_of_union.
    intros [Href|Href]; first by apply Hclosed.
    rewrite /affected elem_of_dom in Href. destruct Href as [p Hp].
    apply map_lookup_filter_Some in Hp as [Hp _]. by apply elem_of_dom; exists p.
  Qed.

  Lemma disconnected_view w ref k obj d :
    registry w !! ref = Some (k, obj) -> object_at (cyclic_heap w) ref d ->
    ref ∈ disconnected w ->
    inspect_cyclic w ref = Some (WeakEntry k None (hd_error (extra_edges d))).
  Proof.
    intros Hlink Href Hclosed.
    by rewrite /inspect_cyclic Hlink Href /visible_target bool_decide_true.
  Qed.

  Lemma connected_view w ref :
    ref ∉ disconnected w -> inspect_cyclic w ref = inspect_weak (underlying w) ref.
  Proof.
    intros Hopen. rewrite /inspect_cyclic /inspect_weak /cyclic_heap /registry.
    destruct (links _ !! ref) as [[k obj]|]; last done.
    destruct (weak_heap _ !! ref) as [[d|]|]; try done.
    by rewrite /visible_target bool_decide_false.
  Qed.

  Lemma disconnect_target w group obj ref info :
    obj ∈ group -> inspect_cyclic (disconnect w group) ref = Some info ->
    target info ≠ Some obj.
  Proof.
    intros Hobj. rewrite /inspect_cyclic.
    change (registry (disconnect w group)) with (registry w).
    destruct (registry w !! ref) as [[k y]|] eqn:Hlink; last discriminate.
    destruct (cyclic_heap _ !! ref) as [[d|]|]; try discriminate.
    intros [= <-] Htarget. simpl in Htarget. rewrite /visible_target in Htarget.
    revert Htarget. case_bool_decide as Hopen; first discriminate. intros Htarget.
    apply weak_target_exact in Htarget as [-> _]. apply Hopen.
    rewrite /disconnect /= elem_of_union. right. by apply (proj2 (affected_link _ _ _ _ _ Hlink)); right.
  Qed.

  Lemma disconnect_idempotent w group :
    disconnect (disconnect w group) group = disconnect w group.
  Proof.
    rewrite /disconnect. simpl.
    change (affected (CyclicWeak _ _) group) with (affected w group).
    f_equal. set_solver.
  Qed.

  (* A callback is eligible only for a previously connected reference
     outside the unreachable set. Keep the callback edge intact. *)
  Definition callback_entry w group ref (link : weak_link Id) :=
    if bool_decide (ref ∉ disconnected w /\ ref ∉ group /\ link.2 ∈ group) then
      match cyclic_heap w !! ref with
      | Some (Some d) => hd_error (extra_edges d)
      | _ => None
      end
    else None.

  Definition selected_callbacks (allow : bool) w group : gmap Id Id :=
    if allow then map_imap (callback_entry w group) (registry w) else ∅.

  Definition eligible w group ref cb :=
    exists k obj d, registry w !! ref = Some (k, obj) /\
      ref ∉ disconnected w /\ ref ∉ group /\ obj ∈ group /\
      object_at (cyclic_heap w) ref d /\ hd_error (extra_edges d) = Some cb.

  Lemma callback_selected allow w group ref cb :
    selected_callbacks allow w group !! ref = Some cb <->
    allow = true /\ eligible w group ref cb.
  Proof.
    destruct allow; last by rewrite /selected_callbacks lookup_empty; split;
      [intros Hbad|intros [Hbad _]]; discriminate.
    rewrite /selected_callbacks map_lookup_imap /eligible. split.
    - destruct (registry w !! ref) as [[k obj]|] eqn:Hlink; last discriminate.
      rewrite /= /callback_entry /=. case_bool_decide as Hgroup; last discriminate.
      destruct (cyclic_heap w !! ref) as [[d|]|] eqn:Href; try discriminate.
      intros Hcb. split; first done. exists k, obj, d. unfold object_at. naive_solver.
    - intros [_ (k & obj & d & Hlink & Hopen & Href & Hobj & Hd & Hcb)].
      by rewrite Hlink /= /callback_entry /= bool_decide_true // Hd.
  Qed.

  (* Concrete runtimes may impose their own order on the selected
     callbacks. Every eligible identity occurs exactly once. *)
  Definition scheduled allow w group (jobs : list (Id * Id)) :=
    NoDup jobs.*1 /\
    forall ref cb, (ref,cb) ∈ jobs <-> selected_callbacks allow w group !! ref = Some cb.

  Lemma schedule_exists allow w group :
    scheduled allow w group (map_to_list (selected_callbacks allow w group)).
  Proof. split; [apply NoDup_fst_map_to_list|intros ref cb; apply elem_of_map_to_list]. Qed.

  Lemma scheduled_once allow w group jobs ref cb :
    scheduled allow w group jobs -> (ref,cb) ∈ jobs ->
    ref ∈ disconnected (disconnect w group) /\
    forall later allow' group', disconnected (disconnect w group) ⊆ disconnected later ->
      selected_callbacks allow' later group' !! ref = None.
  Proof.
    intros [_ Hjobs] Hjob. apply Hjobs, callback_selected in Hjob.
    destruct Hjob as [_ (k & obj & d & Hlink & _ & _ & Hobj & _)].
    have Hclosed : ref ∈ disconnected (disconnect w group).
    { rewrite /disconnect /= elem_of_union. right.
      by apply (proj2 (affected_link _ _ _ _ _ Hlink)); right. }
    split; first done. intros later allow' group' Hmore.
    apply eq_None_not_Some. intros [cb' Hcb].
    apply callback_selected in Hcb as [_ (k' & obj' & d' & _ & Hopen & _)].
    apply Hopen. by apply Hmore.
  Qed.

  Lemma silent_schedule w group jobs :
    scheduled false w group jobs <-> jobs = [].
  Proof.
    split.
    - intros [_ Hjobs]. destruct jobs as [|[ref cb] tail]; first done.
      specialize (Hjobs ref cb). have Hjob := proj1 Hjobs (ltac:(by left)).
      apply callback_selected in Hjob as [Hbad _]. discriminate.
    - intros ->. split; first constructor. intros ref cb.
      by rewrite elem_of_nil /selected_callbacks lookup_empty; split; [contradiction|discriminate].
  Qed.
End Clearing.


Section Survival.
  Context `{Countable Id}.
  Implicit Types (w : cyclic_weak Id) (ref obj cb : Id) (roots : gmultiset Id).

  Lemma garbage_exact w roots obj :
    obj ∈ garbage w roots <-> live (cyclic_heap w) obj /\ obj ∉ mark (cyclic_heap w) roots.
  Proof.
    rewrite /garbage elem_of_dom. split.
    - intros [d Hd]. apply candidate_lookup in Hd as [Hd Hmark]. split; [by exists d|done].
    - intros [[d Hd] Hmark]. exists d. by apply candidate_lookup.
  Qed.

  Lemma scheduled_survive w roots allow jobs ref cb :
    heap_closed (cyclic_heap w) -> rooted (cyclic_heap w) roots ->
    scheduled allow w (garbage w roots) jobs -> (ref,cb) ∈ jobs ->
    ref ∈ mark (cyclic_heap w) roots /\ cb ∈ mark (cyclic_heap w) roots.
  Proof.
    intros Hclosed Hroots [_ Hjobs] Hjob. apply Hjobs, callback_selected in Hjob.
    destruct Hjob as [_ (k & obj & d & _ & _ & Href & _ & Hd & Hcb)].
    have Hmarked : ref ∈ mark (cyclic_heap w) roots.
    { destruct (decide (ref ∈ mark (cyclic_heap w) roots)); first done.
      exfalso. apply Href, garbage_exact. split; [by exists d|done]. }
    split; first done. apply (proj2 (mark_exact _ _ Hclosed Hroots _)). eapply ReachEdge.
    - exact (proj1 (mark_exact _ _ Hclosed Hroots _) Hmarked).
    - exact Hd.
    - right; right; left. destruct (extra_edges d) as [|y ys]; first discriminate.
      simpl in Hcb. injection Hcb as ->. by left.
  Qed.
End Survival.

Section Operations.
  Context `{Countable Id} {E : Type}.
  Variable hooks : weak_hooks Id E.
  Implicit Types (w : cyclic_weak Id) (ref obj cls : Id) (listener : option Id).

  Definition register_cyclic w ref cls k obj listener :=
    CyclicWeak (register_weak (underlying w) ref cls k obj listener) (disconnected w).

  (* Reuse of a callback-free object is possible only if its weak
     association is still active. A fresh identity is unaffected by
     the prior history of weak references to this target. *)
  Definition cyclic_model : weak_model (cyclic_weak Id) Id E := {|
    py_none := none_id hooks;
    weakly_referenceable := λ w, supports_weak hooks (underlying w);
    callable := λ w, is_callable hooks (underlying w);
    weak_view := inspect_cyclic;
    get_or_create := λ k obj cb w out after,
      weak_creation hooks k obj cb (underlying w) out (underlying after) /\
      disconnected after = disconnected w /\
      match out with Returned ref => ref ∉ disconnected w | Raised _ => True end;
    invalid_weakref := λ op ref w e after,
      on_invalid_weak hooks op ref (underlying w) e (underlying after) /\
      disconnected after = disconnected w
  |}.

  Lemma cyclic_read w ref k obj op :
    registry w !! ref = Some (k, obj) -> live (cyclic_heap w) ref ->
    read_weak cyclic_model op ref w (Returned (visible_target w ref obj)) w.
  Proof.
    intros Hlink [d Hd]. by rewrite /read_weak /= /inspect_cyclic Hlink Hd.
  Qed.

  Lemma disconnected_read w ref k obj op :
    registry w !! ref = Some (k, obj) -> live (cyclic_heap w) ref -> ref ∈ disconnected w ->
    read_weak cyclic_model op ref w (Returned None) w.
  Proof.
    intros Hlink Hlive Hclosed. have Hread := cyclic_read w ref k obj op Hlink Hlive.
    by rewrite /visible_target bool_decide_true // in Hread.
  Qed.

  Lemma disconnected_all w (group : gset Id) obj :
    obj ∈ group -> detached cyclic_model obj (disconnect w group).
  Proof. intros Hobj ref info Hinfo. exact (disconnect_target w group obj ref info Hobj Hinfo). Qed.

  Lemma cyclic_creation w ref k obj listener :
    ref ∉ disconnected w ->
    make_weak (stored_weak hooks) k obj listener (underlying w) (Returned ref)
      (register_weak (underlying w) ref (weak_class hooks k) k obj listener) ->
    make_weak cyclic_model k obj listener w (Returned ref)
      (register_cyclic w ref (weak_class hooks k) k obj listener).
  Proof.
    intros Hfresh [Hcreate [Hsupported Hview]]. split.
    - split; first done. split; done.
    - split; first done. simpl. by rewrite connected_view.
  Qed.

  Lemma cyclic_no_reuse w ref k obj listener after :
    ref ∈ disconnected w -> ~make_weak cyclic_model k obj listener w (Returned ref) after.
  Proof. intros Hclosed [[_ [_ Hopen]] _]. contradiction. Qed.
End Operations.


Section Delivery.
  Context `{Countable Id} {E : Type}.
  Variable model : cleanup_model (cyclic_weak Id) Id E.

  (* The callback can resurrect the target and create other references
     to it. What must stay dead is the particular scheduled reference.
     Release its temporary roots before starting the next callback. *)
  Inductive cyclic_delivery : list (Id * Id) -> cyclic_weak Id -> cyclic_weak Id -> Prop :=
  | CyclicDone w : cyclic_delivery [] w w
  | CyclicNext ref cb rest w out mid resumed next after :
      dead model w ref -> notify model cb ref w out mid ->
      (match out with
       | Returned value => drop_result model value mid resumed
       | Raised e => unraisable model (Some cb) e mid resumed
       end) ->
      release_roots model [(ref,cb)] resumed next ->
      cyclic_delivery rest next after ->
      cyclic_delivery ((ref,cb) :: rest) w after.

  Lemma callback_sees_cleared ref cb rest w after :
    cyclic_delivery ((ref,cb) :: rest) w after ->
    dead model w ref /\ exists next, cyclic_delivery rest next after.
  Proof. intros Hrun. inversion Hrun; subst. eauto. Qed.
End Delivery.
