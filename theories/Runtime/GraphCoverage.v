From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph.

(* Compare the live domains of two finite snapshots. Tombstones are
   deliberately excluded. Record contents may differ between heaps. *)
Section Coverage.
  Context `{Countable Id}.
  Variable h k : object_heap Id.

  Definition check_coverage := check_roots k (elements (dom (records h))).
  Lemma check_coverage_exact : check_coverage = true ↔ (∀ x,live h x -> live k x).
  Proof.
    rewrite /check_coverage check_roots_exact Forall_forall. split.
    - intros Hcover x [d Hd]. apply Hcover,elem_of_elements,elem_of_dom.
      exists d. by rewrite /records lookup_omap Hd.
    - intros Hcover x Hx. apply elem_of_elements,elem_of_dom in Hx as [d Hd].
      apply Hcover. exists d. by apply lookup_omap_id_Some.
  Qed.
End Coverage.
