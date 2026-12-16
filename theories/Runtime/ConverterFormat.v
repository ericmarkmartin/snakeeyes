From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text ParseArgs ParseUnits.

(* Compute the minimum from the actual O& format, stopping before
   optional units and diagnostic suffixes. *)
Fixpoint minimum (bytes : text) :=
  match bytes with 79%Z::38%Z::tail => S (minimum tail) | _ => 0%nat end.

Lemma minimum_exact {W O A Y E} (units : unit_model W O A Y E)
    (codes : ∀ a, spelling units a = [79%Z;38%Z]) n us bytes :
  valid units n us bytes -> minimum bytes = n.
Proof.
  revert us bytes. induction n as [|n IH]; intros [|a us] bytes [[Hlen Hmax] Hok];
    simpl in Hlen,Hmax; try lia.
  - by destruct Hok as [->|[s [-> | ->]]].
  - by destruct Hok as [->|[s [-> | ->]]].
  - have Hbody : ParseUnits.body units (S n) (a::us) = [79%Z;38%Z] ++ ParseUnits.body units n us
      by rewrite /ParseUnits.body /= codes.
    rewrite Hbody in Hok.
    destruct Hok as [->|[s [-> | ->]]]; simpl; f_equal; apply IH with us;
      split; try lia; [by left|right; eauto|right; eauto].
Qed.
