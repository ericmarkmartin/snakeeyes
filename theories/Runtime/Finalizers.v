From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset.
From SnakeEyes.Runtime Require Import Objects Collection Tracing Result Effects.
Require SnakeEyes.Runtime.GC.

(* An optional cyclic-collection policy with one finalizer invocation per
   registered identity. The finalizer table also records past invocations
   for resurrected and retired objects. *)
Record finalizer_world (Id : Type) `{Countable Id} := FinalizerWorld {
  graph : object_heap Id;
  roots : gmultiset Id;
  finalizers : gmap Id bool
}.
Arguments finalizer_world _ {_ _}.
Arguments FinalizerWorld {Id _ _} _ _ _.
Arguments graph {Id _ _} _.
Arguments roots {Id _ _} _.
Arguments finalizers {Id _ _} _.

Section Policy.
  Context `{Countable Id}.
  Implicit Types (x y : Id) (w after next : finalizer_world Id).

  Definition valid_world w := heap_closed (graph w) /\ rooted (graph w) (roots w) /\
    forall x, finalizers w !! x = Some false -> live (graph w) x.

  Definition armed w x := finalizers w !! x = Some false.
  Definition called w x := finalizers w !! x = Some true.
  Definition remembered w after := forall x, called w x -> called after x.

  Definition register w x := FinalizerWorld (graph w) (roots w) (<[x := false]> (finalizers w)).
  Definition start w x :=
    FinalizerWorld (graph w) (roots w ⊎ {[+ x +]}) (<[x := true]> (finalizers w)).
  Definition finish w x := FinalizerWorld (graph w) (roots w ∖ {[+ x +]}) (finalizers w).
  Definition protected w x := called w x /\ x ∈ roots w.

  (* Before retirement every still-armed object must be reachable.
     If callbacks created more garbage, the driver must process it. *)
  Definition ready w := forall x, armed w x -> x ∈ mark (graph w) (roots w).
  Definition reclaimed w := candidates (graph w) (roots w).
  Definition retire w := FinalizerWorld (sweep (graph w) (roots w)) (roots w) (finalizers w).

  Lemma start_protected w x : protected (start w x) x.
  Proof.
    split; first by rewrite /called /= lookup_insert_eq.
    rewrite /= gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. by right.
  Qed.

  Lemma start_remembers w x : remembered w (start w x).
  Proof.
    intros y Hy. rewrite /called /=.
    destruct (decide (x = y)) as [->|Hne]; by rewrite ?lookup_insert_eq ?lookup_insert_ne.
  Qed.

  Lemma already_called w x : called w x -> ~armed w x.
  Proof. rewrite /called /armed. congruence. Qed.

  Lemma retirement_valid w : valid_world w -> ready w -> valid_world (retire w).
  Proof.
    intros (Hclosed & Hroot & Hlive) Hready.
    destruct (sweep_valid _ _ Hclosed Hroot) as (Hheap & Hroots & _).
    split; first done. split; first done. intros x Hx.
    destruct (Hlive x Hx) as [d Hd]. exists d. apply sweep_record.
    split; first done. by apply Hready.
  Qed.

  Lemma resurrected w x :
    valid_world w -> reaches (graph w) (roots w) x -> live (graph (retire w)) x.
  Proof.
    intros (Hheap & Hroots & _) Hreach. by apply (sweep_live _ _ _ Hheap Hroots).
  Qed.

  Lemma unreached_retired w x :
    valid_world w -> live (graph w) x -> ~reaches (graph w) (roots w) x ->
    graph (retire w) !! x = Some None.
  Proof.
    intros (Hheap & Hroots & _) [d Hd] Hdead.
    apply (group_member_retired _ _ _ d). by apply (candidates_exact _ _ Hheap Hroots).
  Qed.

  (* A projection for the profile where all live records participate
     in GC. The finalized bit survives resurrection. *)
  Definition gc_header w x :=
    match graph w !! x with
    | Some (Some _) => Some (GC.GCBits true (default false (finalizers w !! x)))
    | _ => None
    end.

  Lemma inspect_resurrected w x :
    valid_world w -> called w x -> reaches (graph w) (roots w) x ->
    GC.inspect GC.IsFinalized true (gc_header (retire w) x) = true.
  Proof.
    intros Hvalid Hcalled Hreach.
    destruct (resurrected w x Hvalid Hreach) as [d Hd].
    by rewrite /gc_header Hd /= Hcalled.
  Qed.
End Policy.

Record finalizer_ops (Id E : Type) `{Countable Id} := FinalizerOps {
  invoke_method : Id -> effect (finalizer_world Id) unit E;
  report_error : Id -> E -> finalizer_world Id -> finalizer_world Id -> Prop
}.
Arguments finalizer_ops _ _ {_ _}.
Arguments FinalizerOps {Id E _ _} _ _.
Arguments invoke_method {Id E _ _} _.
Arguments report_error {Id E _ _} _.

Section Calls.
  Context `{Countable Id} {E : Type}.
  Variable ops : finalizer_ops Id E.
  Implicit Types (x y : Id) (w after : finalizer_world Id).

  Definition callback x w after :=
    exists out mid, invoke_method ops x w out mid /\
      match out with
      | Returned tt => after = mid
      | Raised e => report_error ops x e mid after
      end.

  (* The driver can have selected the object before a previous
     callback changed the graph. The old mark is never used to sweep. *)
  Definition finalize_one x w after :=
    armed w x /\ exists returned, callback x (start w x) returned /\
      protected returned x /\ remembered (start w x) returned /\ after = finish returned x.

  Lemma finalize_recorded x w after :
    finalize_one x w after -> called after x /\ remembered w after.
  Proof.
    intros (_ & returned & _ & [Hdone _] & Hremember & ->).
    split; first done. intros y Hy. apply Hremember. by apply start_remembers.
  Qed.

  Inductive pass : list Id -> finalizer_world Id -> finalizer_world Id -> Prop :=
  | PassDone w : pass [] w w
  | PassStep x rest w mid after :
      finalize_one x w mid -> pass rest mid after -> pass (x :: rest) w after.

  Lemma pass_once xs w after :
    pass xs w after -> NoDup xs /\ remembered w after /\
      (forall x, x ∈ xs -> ~called w x /\ called after x).
  Proof.
    intros Hpass. induction Hpass as [w|x rest w mid after Hcall _ (Hnodup & Hkeep & Hrest)].
    - split; first constructor. split; first by intros y Hy. set_solver.
    - destruct (finalize_recorded _ _ _ Hcall) as [Hdone Hremember]. split.
      + constructor; last done. intros Hx. exact (proj1 (Hrest x Hx) Hdone).
      + split; first by intros y Hy; apply Hkeep, Hremember.
        intros y. rewrite elem_of_cons. intros [->|Hy].
        * split; last by apply Hkeep. intros Hold. exact (already_called _ _ Hold (proj1 Hcall)).
        * destruct (Hrest _ Hy) as [Hbefore Hafter]. split; last done.
          by intros Hold; apply Hbefore, Hremember.
  Qed.

  (* This precise cycle counts the records retired by the final trace.
     It assumes no change to the enable flag and no uncollectable set. *)
  Definition traced_cycle : GC.cycle (finalizer_world Id) :=
    λ s n k result, exists xs checked, pass xs (GC.payload s) checked /\ ready checked /\
      n = size (reclaimed checked) /\ k = 0 /\
      result = GC.GCState (GC.enabled s) true (retire checked).

  Lemma pass_collect xs w after :
    pass xs w after -> ready after ->
    GC.collect traced_cycle (GC.GCState true false w) (Z.of_nat (size (reclaimed after)))
      (GC.GCState true false (retire after)).
  Proof.
    intros Hpass Hready. exists (size (reclaimed after)), 0, true, (retire after).
    split; first by exists xs, after. by rewrite Nat.add_0_r.
  Qed.
End Calls.
