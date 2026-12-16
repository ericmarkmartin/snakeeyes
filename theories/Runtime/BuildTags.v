From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text BuildValue BuildFormat.
Local Open Scope Z_scope.

(* Recover candidate tags from the normalized bytes, then require the
   entire spelling to agree. This last comparison also checks grouping
   and excludes unsupported suffixes such as O&. *)
Definition grouping_of (s : text) :=
  match s with
  | 40 :: _ => ExplicitTuple
  | _ => Automatic
  end.

Fixpoint modes_of (s : text) : list ownership :=
  match s with
  | [] => []
  | 79 :: tail => Retain :: modes_of tail
  | 78 :: tail => Transfer :: modes_of tail
  | _ :: tail => modes_of tail
  end.

Definition parse (s : text) :=
  let cleaned : text := rename <$> strip s in
  let how := grouping_of cleaned in
  let tags := modes_of cleaned in
  if bool_decide (cleaned = pattern how tags) then Some (how,tags) else None.

Lemma grouping_pattern how tags : grouping_of (pattern how tags) = how.
Proof. destruct how; last done. by destruct tags as [|[] tags]. Qed.

Lemma modes_tail tags (tail : text) :
  modes_of tail = [] -> modes_of ((unit_code <$> tags) ++ tail) = tags.
Proof.
  intros Htail. induction tags as [|[] tags IH]; first done; by rewrite /= IH.
Qed.

Lemma modes_pattern how tags : modes_of (pattern how tags) = tags.
Proof.
  destruct how; last by apply (modes_tail tags [41]).
  rewrite /pattern -{1}(app_nil_r (unit_code <$> tags)). by apply modes_tail.
Qed.

Theorem parse_exact s how tags :
  parse s = Some (how,tags) <-> accepts how tags s.
Proof.
  split.
  - unfold parse. case_bool_decide as H; last done. intros [= <- <-]. done.
  - intros H. unfold parse. rewrite H grouping_pattern modes_pattern. by case_bool_decide.
Qed.

Example spaced_pair :
  parse [32;40;83;58;9;78;44;41] = Some (ExplicitTuple,[Retain;Transfer]).
Proof. done. Qed.

Example reject_suffix : parse [79;38] = None.
Proof. done. Qed.

Example reject_unclosed : parse [40;79;78] = None.
Proof. done. Qed.
