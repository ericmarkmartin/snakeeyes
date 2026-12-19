From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Tracing Finalizers.
Require SnakeEyes.Runtime.GC.

(* A pass includes method effects before the final trace. Only the
   graph at the end of that pass determines the collection count. *)
Section Pass.
  Context `{Countable Id} {E : Type}.
  Variable ops : finalizer_ops Id E.
  Implicit Types (w u v : finalizer_world Id).

  Definition silent w := ∀ x, ¬armed w x.
  Definition settled w u :=
    ready u ∧ (∃ xs, pass ops xs w u) ∧
    ∀ xs v, pass ops xs w v -> ready v -> v = u.

  Lemma no_calls w xs v :
    silent w -> pass ops xs w v -> xs = [] ∧ v = w.
  Proof.
    intros Hnone Hpass. inversion Hpass as [|x rest initial mid after [Harmed _] _]; subst.
    - done.
    - by destruct (Hnone x Harmed).
  Qed.

  Lemma unchanged w : silent w -> settled w w.
  Proof.
    intros Hnone. split; first by intros x Hx; destruct (Hnone x Hx).
    split; first by exists []; constructor.
    intros xs v Hpass _. exact (proj2 (no_calls _ _ _ Hnone Hpass)).
  Qed.

  (* Even with several admissible schedules, the first call can
     determine the rest of the pass. The check of [ready] rules out
     a silent choice in the original world. *)
  Lemma forced w u v :
    ¬ready w -> (∃ x, finalize_one ops x w u) ->
    (∀ x t, finalize_one ops x w t -> t = u) ->
    settled u v -> settled w v.
  Proof.
    intros Hneeded [x Hstep] Hnext (Hready & [xs Hxs] & Hlast).
    split; first done. split.
    - exists (x :: xs). by econstructor; eassumption.
    - intros ys t Hpass Hstop. inversion Hpass as [|z rest initial mid after Hfirst Htail]; subst.
      + by destruct (Hneeded Hstop).
      + rewrite (Hnext _ _ Hfirst) in Htail. by eapply Hlast.
  Qed.

  Theorem exact_count w u n after :
    settled w u ->
    GC.collect (traced_cycle ops) (GC.GCState true false w) n after ↔
    n = Z.of_nat (size (reclaimed u)) ∧ after = GC.GCState true false (retire u).
  Proof.
    intros (Hr & [xs Hrun] & Hu). split.
    - intros (m & k & on & v & (ys & t & Hstep & Hready & -> & -> & Heq) & -> & ->).
      change (pass ops ys w t) in Hstep.
      specialize (Hu _ _ Hstep Hready). subst t.
      injection Heq as -> ->. by rewrite Nat.add_0_r.
    - intros [-> ->]. by apply (pass_collect ops xs).
  Qed.
End Pass.
