From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects.

(* Read the complete payload by identity, including on a tuple subclass.
   Method lookup and class-specific overrides are separate operations. *)
Definition read_tuple `{Countable Id} (h : object_heap Id) (x : Id) :=
  match h !! x with
  | Some (Some d) => match kind d with TupleItems xs => Some xs | _ => None end
  | _ => None
  end.

Lemma read_tuple_exact `{Countable Id} h (x : Id) xs :
  read_tuple h x = Some xs <-> ∃ d, object_at h x d ∧ kind d = TupleItems xs.
Proof.
  split; last first.
  { intros (d & Hd & Hkind). by rewrite /read_tuple Hd Hkind. }
  rewrite /read_tuple. destruct (h !! x) as [[d|]|] eqn:Hx; try discriminate.
  destruct (kind d) eqn:Hkind; try discriminate. intros [= <-]. by exists d.
Qed.
