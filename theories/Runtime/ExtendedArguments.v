From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Evaluation VectorArguments ExtendedStages.

(* The old keyword format is an ordered list of pairs. This decoder
   never merges keys. A repeated name remains visible to the callee. *)
Section Decode.
  Context {O : Type}.
  Fixpoint pairs (words : list O) : option (list (O * O)) :=
    match words with
    | [] => Some []
    | [_] => None
    | key :: value :: rest => ((key,value) ::.) <$> pairs rest
    end.

  Lemma pairs_interleave xs : pairs (interleave xs) = Some xs.
  Proof.
    induction xs as [|[x y] xs IH]; first done. simpl. by rewrite IH.
  Qed.

  Lemma pairs_exact words kvs : pairs words = Some kvs ↔ words = interleave kvs.
  Proof.
    split; last by intros ->; apply pairs_interleave.
    revert words. induction kvs as [|[k v] xs IH]; intros [|a [|b words]] Hpair;
      try done; simpl in Hpair; destruct (pairs words) as [ys|] eqn:Hys; try done.
    injection Hpair as -> -> ->. by rewrite (IH _ Hys).
  Qed.

  (* Keep the grouping used by the argument loans. The first component
     is code/globals/locals, the second the three arrays and the third
     the two nullable trailing handles. *)
  Definition grouped :=
    (O * O * option O * (list O * list O * list O) * (option O * option O))%type.

  Definition flatten (x : request O) : grouped :=
    let env := x.1 in let p := x.2 in let a := arguments p in
    ((compiled env,global_dict env,local_map env),
      (vector_positional a,interleave (vector_keywords a),defaults p),
      (keyword_defaults p,closure p)).

  Definition assemble (g : grouped) : option (request O) :=
    let '((co,g,l),(args,words,ds),(kd,cells)) := g in
    (λ kvs,(Env co g l,Params (VectorArgs args kvs) ds kd cells)) <$> pairs words.

  Lemma roundtrip x : assemble (flatten x) = Some x.
  Proof.
    destruct x as [[co g l] [[args kw] ds kd cells]]. simpl.
    by rewrite pairs_interleave.
  Qed.

  Theorem exact g x : assemble g = Some x ↔ g = flatten x.
  Proof.
    split; last by intros ->; apply roundtrip.
    destruct g as [[[[co g] l] [[args words] ds]] [kd cells]]. simpl.
    destruct (pairs words) as [kvs|] eqn:Hpair; last done.
    apply pairs_exact in Hpair. intros [= <-]. by subst words.
  Qed.
End Decode.
