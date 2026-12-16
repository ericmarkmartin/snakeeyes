From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionEval.

Section Sequence.
  Context {W Id A V : Type}.
  Variable run : A -> evaluation W Id V.
  Hypothesis Hcontinue : ∀ e, continues (run e).

  (* Both statements keep the failure continuation unchanged. In
     particular, evaluating the prefix may skip the entire suffix. *)
  Lemma evaluate_all_app xs ys w post fail :
    evaluate_all run (xs ++ ys) w post fail <->
    evaluate_all run xs w (λ vs t, evaluate_all run ys t
      (λ ws, post (vs ++ ws)) fail) fail.
  Proof.
    induction xs as [|x xs IH] in w,post |- *; first done.
    cbn [app evaluate_all]. apply Hcontinue. intros v t. apply IH.
  Qed.

  Lemma evaluate_all_length xs w post post' fail :
    (∀ vs t, length vs = length xs -> post vs t <-> post' vs t) ->
    (evaluate_all run xs w post fail <-> evaluate_all run xs w post' fail).
  Proof.
    induction xs as [|x xs IH] in w,post,post' |- *; intros Hpost.
    - by apply Hpost.
    - cbn [evaluate_all]. apply Hcontinue. intros v t. apply IH.
      intros vs u Hlen. by apply Hpost; cbn; rewrite Hlen.
  Qed.
End Sequence.

Lemma as_objects_app {Id} (xs ys : list (datum Id)) :
  as_objects (xs ++ ys) =
    match as_objects xs, as_objects ys with
    | Some vs, Some ws => Some (vs ++ ws)
    | _, _ => None
    end.
Proof.
  induction xs as [|[x|z] xs IH]; cbn.
  - by destruct (as_objects ys).
  - rewrite IH. by destruct (as_objects xs), (as_objects ys).
  - done.
Qed.

Lemma as_objects_length {Id} (xs : list (datum Id)) vs :
  as_objects xs = Some vs -> length vs = length xs.
Proof.
  induction xs as [|[x|z] xs IH] in vs |- *; cbn; try done.
  - by intros [= <-].
  - intros (tail & H & ->)%fmap_Some. cbn. by rewrite (IH _ H).
Qed.
