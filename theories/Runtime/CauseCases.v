From Stdlib Require Import List ssreflect ZArith.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph ExceptionFields CacheProgram
  ContextEdge ContextActions ContextCases CauseActions.
Import ListNotations.

(* Reuse the same owner, aliases and finalizer as the context example.
   The previous writable edge is now a protected context and the new
   writable edge is the cause. *)
Definition target := Some next.
Definition focus := Site src (record site target) (pool site).
Definition data := Metadata args_id None None false [76%Z;105%Z;110%Z;107%Z] None singleton.
Definition fields := CauseActions.model focus old data target.
Definition first := heap focus (current entry).
Definition last := heap focus (current result).
Definition survivors := roots [src;singleton].
Definition transfer w := after focus old w target (roots caller) target.

Lemma closed : heap_closed first.
Proof. apply check_closed_exact. by vm_compute. Qed.
Lemma live_inputs : rooted first (roots caller).
Proof. apply check_inputs. by vm_compute. Qed.

Lemma called : fires focus old old (write entry target) (roots caller) target = true.
Proof. by vm_compute. Qed.
Lemma completes : transfer entry = result.
Proof. by vm_compute. Qed.

(* A false suppression bit becomes true before releasing the old cause.
   The finalizer observes the published object and clears just the cause. *)
Lemma replacement :
  suppressed fields entry src = false ∧
  let mid := write entry target in
  let t := transfer entry in
  suppressed fields mid src = true ∧ linked fields Cause mid src = target ∧
  history t = history result ∧ linked fields Cause t src = None ∧
  suppressed fields t src = true.
Proof.
  split; first done.
  exact (CauseActions.reentered focus old data target entry old next
    (roots caller) target eq_refl called).
Qed.

Lemma context_survives :
  next ∉ survivors ∧
  object_at (sweep last survivors) src (record site target) ∧
  object_at (sweep last survivors) next base ∧
  candidates last survivors !! old = Some previous.
Proof.
  split; last by vm_compute.
  rewrite /survivors /roots elem_of_list_to_set_disj !elem_of_cons elem_of_nil.
  unfold next,src,singleton. intuition discriminate.
Qed.

(* Installing the same context again makes two edges. One more
   assignment returns the old occurrence for a quiet release. *)
Definition twice := transfer (transfer result).
Lemma repeated :
  twice = release next target (write (write result target) target) ∧
  extra_edges (record focus (current twice)) = [next;next;args_id].
Proof. by vm_compute. Qed.
