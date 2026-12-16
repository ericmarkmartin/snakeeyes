From Stdlib Require Import Lia ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Methods Collection Tracing.
From SnakeEyes.Palladium Require Import SavedGlobalModel SavedGlobalGraph BoundGraph BoundProgram.

(* This graph has no strong edges to the bound wrappers. Each one
   survives precisely while some root holds it. *)
Lemma no_wrapper_edge phase history y d obj :
  20 ≤ obj -> object_at (method_heap (phase,history)) y d -> ¬ strong_edge d obj.
Proof.
  intros Hrange. induction history as [|old rest IH].
  - intros Hy Hedge.
    destruct (proj1 (method_closed _ _ _ Hy) obj Hedge) as (record & Hobj).
    unfold object_at in Hobj.
    rewrite unallocated_method in Hobj; [done|exact Hrange].
  - unfold object_at, method_heap. cbn [fst snd method_rows].
    rewrite lookup_insert_Some. intros [[_ [= <-]]|[_ Hentry]].
    + rewrite -children_exact. destruct old; simpl; set_solver by lia.
    + by apply IH.
Qed.

Lemma reachable_wrapper phase history rs obj :
  20 ≤ obj -> reaches (method_heap (phase,history)) rs obj <-> obj ∈ rs.
Proof.
  intros Hrange. split; last by constructor.
  inversion 1; subst; first done. exfalso. by eapply no_wrapper_edge.
Qed.

Lemma initial_function_detached y d :
  object_at (method_start EchoInstalled) y d -> ¬ strong_edge d 5.
Proof.
  unfold object_at, method_start, method_base.
  intros Hentry.
  do 3 (rewrite lookup_insert_Some in Hentry; destruct Hentry as [[_ [= <-]]|[_ Hentry]];
    first by rewrite -children_exact -bool_decide_eq_false).
  exact (picker_unlinked _ _ Hentry).
Qed.

(* After the class edit only a wrapper that captured the old method
   can keep an edge to function 5. Wrappers for 8 are irrelevant. *)
Lemma remaining_method_edge history y d :
  object_at (method_heap (EchoInstalled,history)) y d -> strong_edge d 5 ->
  20 ≤ y ∧ registered_method y history = Some 5.
Proof.
  induction history as [|old rest IH].
  - intros Hy Hedge. exfalso. exact (initial_function_detached _ _ Hy Hedge).
  - unfold object_at, method_heap. cbn [fst snd method_rows registered_method].
    rewrite lookup_insert_Some. intros [[Heq [= <-]]|[Hne Hentry]] Hedge.
    + subst y. rewrite Nat.eqb_refl. split; first by unfold fresh_wrapper; lia.
      rewrite -children_exact in Hedge.
      by destruct old.
    + rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Hne)). by apply IH.
Qed.

Theorem old_function_sweep history rs :
  let h := method_heap (EchoInstalled,history) in
  rooted h rs ->
  (live (sweep h rs) 5 <->
    5 ∈ rs ∨ ∃ obj, obj ∈ rs ∧ registered_method obj history = Some 5).
Proof.
  intros h Hroots. rewrite (sweep_live _ _ _ (method_closed _) Hroots).
  split.
  - inversion 1 as [y Hroot|obj d y Hpath Hobj Hedge]; subst; first by left.
    destruct (remaining_method_edge _ _ _ Hobj Hedge) as [Hrange Hreg].
    right. exists obj. split; last done. exact (proj1 (reachable_wrapper EchoInstalled history rs obj Hrange) Hpath).
  - intros [Hroot|(obj & Hroot & Hreg)]; first by constructor.
    eapply ReachEdge with (x := obj) (d := method_record 0 5 2).
    + by constructor.
    + exact (registered_record EchoInstalled history obj 5 Hreg).
    + right. right. left. by left.
Qed.
