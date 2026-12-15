From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Indexed SequenceStorage DictWalk
  DictStorage GraphExtension.

(* A finite plan can create dictionaries, lists and tuples. New objects
   borrow live references from the current heap, including objects built
   earlier in the plan. Returning a caller root is a separate operation. *)
Inductive payload (Id : Type) :=
| Rows (entries : cells Id)
| Elements (family : array_kind) (items : list Id).
Arguments Rows {Id} _.
Arguments Elements {Id} _ _.

Record allocation (Id : Type) := Allocate {
  address : Id;
  class : Id;
  body : payload Id
}.
Arguments Allocate {Id} _ _ _.
Arguments address {Id} _.
Arguments class {Id} _.
Arguments body {Id} _.

Section Storage.
  Context `{Countable Id}.
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Implicit Types (w next : state) (a : allocation Id) (x : Id)
    (plan : list (allocation Id)).

  Definition header a := SequenceHeader (class a) ∅ [].
  Definition references a :=
    match body a with Rows xs => cell_refs xs | Elements _ items => items end.
  Definition family a :=
    match body a with Rows _ => ListPayload | Elements kind _ => kind end.
  Definition descriptor a := sequence_record (header a) (Published (family a) (references a)).
  Definition install w a :=
    match body a with
    | Rows xs => put_dictionary w (address a) (header a) xs
    | Elements kind items => DictionaryWorld
        (put_payload (sequence_part w) (address a) (header a) (Published kind items))
        (dictionaries w)
    end.
  Definition ready w a :=
    graph w !! address a = None /\ is_class (graph w) (class a) /\
      items_live (sequence_part w) (references a).
  Definition available w a := bool_decide (graph w !! address a = None) &&
    check_class (graph w) (class a) && check_roots (graph w) (references a).

  Lemma available_exact w a : available w a = true <-> ready w a.
  Proof.
    rewrite /available /ready !andb_true_iff bool_decide_eq_true check_class_exact
      check_roots_exact Forall_forall /items_live. tauto.
  Qed.

  Lemma graph_install w a :
    graph (install w a) = <[address a := Some (descriptor a)]> (graph w).
  Proof.
    rewrite /install /descriptor /family /references. destruct (body a); last done.
    by rewrite /= dict_record_edges.
  Qed.

  Lemma installed w a : object_at (graph (install w a)) (address a) (descriptor a).
  Proof. by rewrite /object_at graph_install lookup_insert_eq. Qed.

  Lemma install_live w a x : live (graph w) x -> live (graph (install w a)) x.
  Proof. rewrite graph_install. by apply live_insert. Qed.

  Lemma install_class w a x :
    ready w a -> is_class (graph w) x -> is_class (graph (install w a)) x.
  Proof.
    intros [Hfree _] (d & bases & Hx & Hkind).
    have Hne : address a ≠ x.
    { intros <-. rewrite /object_at Hfree in Hx. discriminate. }
    exists d,bases. by rewrite /object_at graph_install lookup_insert_ne.
  Qed.

  Lemma valid_descriptor w a :
    ready w a -> record_valid (graph (install w a)) (descriptor a).
  Proof.
    intros Hready. have Hclass := install_class w a _ Hready (proj1 (proj2 Hready)).
    split.
    - intros x Hx. apply sequence_edge in Hx as [Hhead|Hitem].
      + rewrite /header_record /header /strong_edge /class_edge /= elem_of_nil in Hhead.
        destruct Hhead as [[<-|[]]|[(name & Hbad)|[[]|[]]]].
        * by apply live_class.
        * by rewrite lookup_empty in Hbad.
      + apply install_live. apply (proj2 (proj2 Hready)).
        by apply full_slot_member.
    - intros x Hx. apply sequence_class_edge in Hx. by rewrite -Hx.
  Qed.

  Lemma consistency w a :
    consistent (sequence_part w) -> dict_consistent w -> ready w a ->
    consistent (sequence_part (install w a)) /\ dict_consistent (install w a).
  Proof.
    intros Hseq Hdict [Hfresh _]. have [Hs Hd] := external_fresh w _ Hseq Hdict Hfresh.
    rewrite /install. destruct (body a); split.
    - by apply update_preserves_sequences.
    - by apply update_dict_consistent.
    - by apply put_consistent.
    - by apply sequence_preserves_dictionaries.
  Qed.

  Lemma list_or_tuple w x c kind items :
    let a := Allocate x c (Elements kind items) in
    storage_contents kind (sequence_part (install w a)) x = Some items.
  Proof.
    intros a. rewrite /storage_contents /install /a /= lookup_insert_eq /= initialized_full.
    by destruct kind.
  Qed.

  Lemma old_sequence w a x kind items :
    ready w a -> consistent (sequence_part w) ->
    storage_contents kind (sequence_part w) x = Some items ->
    storage_contents kind (sequence_part (install w a)) x = Some items.
  Proof.
    intros [Hfresh _] Hseq. rewrite /storage_contents.
    destruct (payloads (sequence_part w) !! x) as [[h phase]|] eqn:Hx; last discriminate.
    have Hne : address a ≠ x.
    { intros <-. have Hbad := Hseq _ _ _ Hx. rewrite /object_at Hfresh in Hbad. discriminate. }
    rewrite /install. destruct (body a); by rewrite /= ?lookup_insert_ne // Hx.
  Qed.

  Lemma old_table w a x rows :
    ready w a -> dict_consistent w ->
    stored_cells w x = Some rows -> stored_cells (install w a) x = Some rows.
  Proof.
    intros [Hfresh _] Hdict. rewrite /stored_cells.
    destruct (dictionaries w !! x) as [[h xs]|] eqn:Hx; last discriminate.
    have Hne : address a ≠ x.
    { intros <-. have Hbad := proj2 (Hdict _ _ _ Hx). rewrite /object_at Hfresh in Hbad. discriminate. }
    rewrite /install. destruct (body a); by rewrite /= ?lookup_insert_ne // Hx.
  Qed.

  (* Check every step before committing any storage. This avoids leaking
     a partially built collection when capacity is exhausted. *)
  Fixpoint prepare w plan : option state :=
    match plan with
    | [] => Some w
    | a :: more => if available w a then prepare (install w a) more else None
    end.

  Lemma prepare_step w a plan next :
    prepare w (a :: plan) = Some next <->
    ready w a /\ prepare (install w a) plan = Some next.
  Proof.
    simpl. rewrite -available_exact. destruct (available w a); first tauto.
    split; [discriminate|by intros [Hbad _]].
  Qed.

  Lemma prepare_live plan w next x :
    prepare w plan = Some next -> live (graph w) x -> live (graph next) x.
  Proof.
    revert w. induction plan as [|a plan IH]; intros w Hplan Hlive.
    - by injection Hplan as ->.
    - apply prepare_step in Hplan as [_ Hplan]. apply (IH _ Hplan). by apply install_live.
  Qed.

  Lemma prepare_result plan w next a :
    prepare w plan = Some next -> a ∈ plan -> live (graph next) (address a).
  Proof.
    revert w. induction plan as [|first more IH]; intros w Hplan Hin; first by inversion Hin.
    apply prepare_step in Hplan as [_ Hplan]. apply elem_of_cons in Hin as [->|Hin].
    - apply (prepare_live _ _ _ _ Hplan). eexists. apply installed.
    - exact (IH _ Hplan Hin).
  Qed.
End Storage.
