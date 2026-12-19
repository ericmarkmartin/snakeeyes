From Stdlib Require Import ssreflect List.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph LastRoot CacheProgram
  ContextEdge ContextActions.
Import ListNotations.

(* Two independent finite heaps. Id 0 is the class. The links that
   matter to collection are explicit, including the frame's back edge. *)
Definition src := 1.
Definition old := 2.
Definition next := 3.
Definition args_id := 4.
Definition singleton := 5.
Definition traceback_id := 6.
Definition locals_id := 7.
Definition ordinary edges := ObjectRecord 0 Ordinary ∅ edges.
Definition base := ordinary [args_id].
Definition common : object_heap nat :=
  <[0 := Some (ObjectRecord 0 (ClassBases []) ∅ [])]>
  (<[args_id := Some (ObjectRecord 0 (TupleItems []) ∅ [])]>
  (<[singleton := Some (ordinary [])]> ∅)).

Definition roots (xs : list nat) : gmultiset nat := list_to_set_disj xs.
Lemma check_inputs h xs :
  check_roots h xs = true -> rooted h (roots xs).
Proof.
  rewrite check_roots_exact Forall_forall. intros Hcheck x Hx.
  by apply Hcheck,elem_of_list_to_set_disj.
Qed.

(* The old finalizer has access to the same receiver and replacement
   as the caller. Neither has an edge back to the old exception. *)
Definition previous := ordinary [src;next;args_id].
Definition site := Site src base
  (<[old := Some previous]> (<[next := Some base]> common)).
Definition caller := [src;next;singleton].
Definition entry := Frame (Some old) [].
Definition result := Frame None
  [Installed (Some next); Observed old (Some next) None; Installed None;
   Released next None None; Released next None None; Released old None (Some next)].
Definition initial := heap site (current entry).
Definition final := heap site (current result).
Definition kept := register (roots caller) (Some next).

Lemma closed : heap_closed initial.
Proof. apply check_closed_exact. by vm_compute. Qed.
Lemma rooted_entry : rooted initial (roots caller).
Proof. apply check_inputs. by vm_compute. Qed.
Lemma call :
  after site old entry (Some next) (roots caller) (Some next) = result.
Proof. by vm_compute. Qed.
Lemma blocked :
  let w := write entry (Some next) in
  fires site old old w (roots caller) (Some old) = false ∧
  fires site old old w (register (roots caller) (Some old)) None = false ∧
  fires site old old (write entry (Some old)) (roots caller) None = false.
Proof. by vm_compute. Qed.
Lemma released_old :
  candidates final kept !! old = Some previous ∧
  object_at (sweep final kept) src base ∧
  object_at (sweep final kept) next base.
Proof. by vm_compute. Qed.

(* One getter keeps a traceback cycle alive even after the original
   receiver reference has gone. After the getter is released only a
   global singleton is rooted. *)
Definition error := ordinary [args_id;traceback_id].
Definition trace := ordinary [locals_id].
Definition locals := ordinary [src].
Definition loop := Site src base
  (<[next := Some error]> (<[traceback_id := Some trace]>
   (<[locals_id := Some locals]> common))).
Definition loop_heap := heap loop (Some next).
Definition outside := roots [singleton].
Definition borrowed := register outside (Some src).
Definition promoted := register outside (Some next).
Definition retained := sweep loop_heap promoted.
Definition lost := candidates retained outside.

Lemma loop_closed : heap_closed loop_heap.
Proof. apply check_closed_exact. by vm_compute. Qed.
Lemma loop_inputs : rooted loop_heap (roots [src;singleton]).
Proof. apply check_inputs. by vm_compute. Qed.
Lemma loop_retained :
  object_at retained src (record loop (Some next)) ∧
  object_at retained next error ∧
  object_at retained traceback_id trace ∧
  object_at retained locals_id locals.
Proof. by vm_compute. Qed.
Lemma loop_not_last : last_root retained outside next = false.
Proof. by vm_compute. Qed.
Lemma loop_lost :
  lost !! src = Some (record loop (Some next)) ∧
  lost !! next = Some error ∧
  lost !! traceback_id = Some trace ∧
  lost !! locals_id = Some locals.
Proof. by vm_compute. Qed.
