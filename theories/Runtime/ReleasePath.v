From Stdlib Require Import ssreflect List Bool.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Collection Tracing LastRoot EdgeTransfer.
Import ListNotations.

(* A finite sequence of last releases. Each index designates one
   occurrence in the current record's extra edges. The root multiset
   contains all occurrences except the one about to be released.
   Records remain allocated until a separate collection. *)
Section Path.
  Context `{Countable Id}.
  Implicit Types (h k : object_heap Id) (x y : Id) (rs : gmultiset Id)
    (d : object_record Id) (path : list nat).

  Definition peel h x d i :=
    detached h x d (take i (extra_edges d)) (drop (S i) (extra_edges d)).

  Fixpoint follow h rs x path {struct path} : option (Id * object_heap Id) :=
    if last_root h rs x then
      match h !! x with
      | Some (Some d) =>
          match path with
          | [] => Some (x,h)
          | i :: tail =>
              match extra_edges d !! i with
              | Some y => follow (peel h x d i) rs y tail
              | None => None
              end
          end
      | _ => None
      end
    else None.

  Inductive releases (rs : gmultiset Id) :
      object_heap Id -> Id -> list nat -> Id -> object_heap Id -> Prop :=
    | Stop h x d : last_root h rs x = true -> object_at h x d -> releases rs h x [] x h
    | Next h x d i tail y z k : last_root h rs x = true -> object_at h x d ->
        extra_edges d !! i = Some y ->
        releases rs (peel h x d i) y tail z k -> releases rs h x (i :: tail) z k.

  Theorem follow_exact h rs x path y k :
    follow h rs x path = Some (y,k) ↔ releases rs h x path y k.
  Proof.
    split.
    - revert h x. induction path as [|i tail IH]; intros h x; simpl;
        destruct (last_root h rs x) eqn:Hlast; last done;
        destruct (h !! x) as [[d|]|] eqn:Hd; try done.
      + intros [= -> ->]. by apply (Stop _ _ _ d).
      + destruct (extra_edges d !! i) as [z|] eqn:Hz; last done.
        intros Hpath. eapply Next; [exact Hlast|exact Hd|exact Hz|]. by apply IH.
    - intros Hpath. induction Hpath as [h x d Hlast Hd|h x d i tail z y k Hlast Hd Hz _ IH];
        unfold object_at in Hd; simpl; rewrite Hlast Hd; first done.
      by rewrite Hz.
  Qed.

  Lemma occurrence d i x :
    extra_edges d !! i = Some x ->
    extra_edges d = take i (extra_edges d) ++ x :: drop (S i) (extra_edges d).
  Proof. intros Hx. symmetry. by apply take_drop_middle. Qed.

  Lemma exclusive rs h x path y k :
    releases rs h x path y k -> last_root k rs y = true ∧ live k y.
  Proof.
    intros Hpath. induction Hpath; last done.
    split; first done. by eexists.
  Qed.

  Lemma stable h k rs :
    (∀ x,reaches h rs x -> h !! x = k !! x) ->
    ∀ y,reaches h rs y ↔ reaches k rs y.
  Proof.
    intros Hkeep y. split; intros p; induction p as [x Hx|x d z Hpath IH Hd He].
    - by apply ReachRoot.
    - eapply ReachEdge; [exact IH| |exact He].
      by rewrite /object_at -(Hkeep x Hpath).
    - by apply ReachRoot.
    - eapply ReachEdge; [exact IH| |exact He].
      by rewrite /object_at (Hkeep x IH).
  Qed.

  (* Every record reachable without the consumed root keeps all of its
     fields. This covers a receiver pointing to a replacement object,
     including the case where the receiver is held by the dying chain. *)
  Theorem unchanged rs h x path y k :
    releases rs h x path y k -> ∀ z,reaches h rs z -> h !! z = k !! z.
  Proof.
    intros Hpath. induction Hpath as [|h x d i tail z y k Hlast Hd Hz Hrest IH]; first done.
    have Hkeep : ∀ q,reaches h rs q -> h !! q = peel h x d i !! q.
    { intros q Hq. rewrite /peel /detached lookup_insert_ne; first done.
      intros ->. by apply (last_unreachable _ _ _ Hlast). }
    intros q Hq. rewrite (Hkeep q Hq). apply IH. by apply (stable _ _ rs Hkeep).
  Qed.

  Theorem reachable rs h x path y k :
    releases rs h x path y k -> ∀ z,reaches h rs z ↔ reaches k rs z.
  Proof. intros Hpath. apply stable. exact (unchanged _ _ _ _ _ _ Hpath). Qed.

  Theorem isolated rs h x path y k :
    releases rs h x path y k -> ¬ reaches h rs y.
  Proof.
    intros Hpath. rewrite (reachable _ _ _ _ _ _ Hpath).
    by apply last_unreachable, (proj1 (exclusive _ _ _ _ _ _ Hpath)).
  Qed.
End Path.
