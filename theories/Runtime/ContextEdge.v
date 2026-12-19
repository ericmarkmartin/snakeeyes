From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Collection Tracing LastRoot
  EdgeTransfer EdgeInstall.

(* One optional BaseException.context slot. The baseline describes the
   receiver without this slot, including any traceback, cause, argument
   or other strong edges tracked by the surrounding runtime. *)
Record context_site (Id : Type) `{Countable Id} := Site {
  owner : Id;
  baseline : object_record Id;
  pool : object_heap Id
}.
Arguments Site {Id _ _}.
Arguments owner {Id _ _}.
Arguments baseline {Id _ _}.
Arguments pool {Id _ _}.

Section Sites.
  Context `{Countable Id}.
  Variable site : context_site Id.
  Local Notation src := (owner site).
  Local Notation base := (baseline site).
  Local Notation fields := (extra_edges base).

  Definition record (value : option Id) :=
    match value with
    | None => base
    | Some x => ObjectRecord (class_id base) (kind base) (attributes base) (x :: fields)
    end.
  Definition heap value := <[src := Some (record value)]> (pool site).

  Lemma present value : object_at (heap value) src (record value).
  Proof. by rewrite /object_at /heap /object_heap lookup_insert_eq. Qed.

  Lemma empty : object_at (pool site) src base -> heap None = pool site.
  Proof. intros Hsrc. by rewrite /heap /object_heap (insert_id _ _ _ Hsrc). Qed.

  Lemma class_fixed value : class_id (record value) = class_id base.
  Proof. by destruct value. Qed.

  Lemma omitted x : omit_edge (record (Some x)) [] fields = record None.
  Proof. unfold omit_edge,record. by destruct base. Qed.

  Lemma erased x : detached (heap (Some x)) src (record (Some x)) [] fields = heap None.
  Proof. by rewrite /detached omitted /heap /object_heap insert_insert decide_True. Qed.

  Lemma target_edge x : strong_edge (record (Some x)) x.
  Proof. right. right. left. by left. Qed.

  Lemma target x : heap_closed (heap (Some x)) -> live (heap (Some x)) x.
  Proof. intros Hclosed. by apply (proj1 (Hclosed _ _ (present _))),target_edge. Qed.

  Lemma install_closed x :
    heap_closed (heap None) -> live (heap None) x -> heap_closed (heap (Some x)).
  Proof.
    rewrite -(erased x). apply (installed_closed _ _ _ [] fields (present _) x). done.
  Qed.

  Lemma follows x rs : reaches (heap (Some x)) rs src -> reaches (heap (Some x)) rs x.
  Proof. intros Hsrc. exact (ReachEdge _ _ _ _ _ Hsrc (present _) (target_edge x)). Qed.

  (* A direct context store can form a cycle. A self edge suffices to
     defeat an immediate last-root rule, but not a tracing sweep when
     there are no other incoming paths. *)
  Lemma self_held rs : last_root (heap (Some src)) rs src = false.
  Proof. exact (edge_keeps_live _ _ _ _ _ (present _) (target_edge src)). Qed.

  Lemma isolated rs value :
    src ∉ rs -> no_incoming (heap value) src -> ¬ reaches (heap value) rs src.
  Proof.
    intros Hroot Hedges Hpath.
    suffices Houtside : ∀ x,reaches (heap value) rs x -> x ≠ src by apply (Houtside _ Hpath).
    intros x Hx. induction Hx as [x Hx|x d y _ IH Hd Hy].
    - by intros ->.
    - intros ->. by apply (Hedges x d IH Hd).
  Qed.

  Lemma self_cycle rs :
    heap_closed (heap (Some src)) -> rooted (heap (Some src)) rs ->
    src ∉ rs -> no_incoming (heap (Some src)) src ->
    candidates (heap (Some src)) rs !! src = Some (record (Some src)).
  Proof.
    intros Hclosed Hroots Houtside Hedges.
    apply (candidates_exact _ _ Hclosed Hroots). split; first apply present.
    by apply isolated.
  Qed.
End Sites.
