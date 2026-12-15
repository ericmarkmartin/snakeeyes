From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Indexed Length.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ArrayCapacity ArrayDrain ArrayProgram.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import LengthHint Collections SequenceIterator ArrayTrace ArrayWorker ArrayResize.
From SnakeEyes.Runtime Require Import HintProgram HintExample ArrayShape.
From SnakeEyes.Runtime Require Import EffectTrace HintTrace ArrayDrainExample.
From SnakeEyes.Runtime Require Import ArrayClient.

(* Each start opens a new construction in the trace. A reader or a
   successful resize can add events, but cannot change that tag. *)
Definition tagged kind w := latest (events w) = Some kind.

Lemma visible kind w x xs amount :
  tagged kind w -> observe kind (put x xs (Finished x amount) w) x = Some xs.
Proof.
  intros H. unfold tagged in H. destruct kind; rewrite /observe /put /= H;
    destruct (decide (x = x)); [done|contradiction|done|contradiction].
Qed.

Section Construction.
  Context {A : Type}.
  Variable kind : array_kind.
  Variable f : failure.
  Variable dst : obj.
  Variable deliver_to : cursor obj -> obj.
  Variable reply : cursor obj -> A.
  Local Notation service := (allocator kind f dst deliver_to reply).
  Local Notation p := (worker (maximum:=maximum) kind service (read f)).
  Local Notation m := (ArrayProgram.model p).

  Lemma opened n w c after :
    seed m n w (Returned c) after -> tagged kind after.
  Proof. by intros [_ ->]. Qed.

  Lemma read_tag it token w r after :
    ArrayDrain.read m it token w r after -> tagged kind w -> tagged kind after.
  Proof.
    intros Hread Htag. apply (read_result p) in Hread.
    change (read f it token w = (r,after)) in Hread. rewrite /read in Hread.
    destruct (input w); first destruct f; injection Hread as _ <-; done.
  Qed.

  Lemma resized stage c amount w dst' after :
    resize kind f stage c amount w = (Moved dst',after) ->
    tagged kind w -> tagged kind after.
  Proof.
    rewrite /resize. destruct f as [| |s|s]; try destruct (same_stage stage s);
      intros H Htag; inversion H; done.
  Qed.

  Lemma prepare_tag stage c item w d after :
    prepare kind service stage c item w = (Returned d,after) ->
    tagged kind w -> tagged kind after.
  Proof.
    rewrite /prepare. destruct (request kind stage c) as [amount|]; last by intros [= _ <-].
    change (ArrayResize.resize service stage c amount w) with (resize kind f stage c amount w).
    destruct (resize kind f stage c amount w) as [[x|e|e] mid] eqn:Hresize; try discriminate.
    intros [= _ <-]. exact (resized _ _ _ _ _ _ Hresize).
  Qed.

  Lemma transferred c x w d after :
    store m c x w (Returned d) after -> tagged kind w -> tagged kind after.
  Proof.
    intros Hstore Htag. apply (stored_result p) in Hstore.
    change (append kind service c x w = (Returned d,after)) in Hstore.
    rewrite /append /bind in Hstore.
    destruct (prepare kind service Grow c (Some x) w) as [[ready|e] mid] eqn:Hready;
      last discriminate.
    injection Hstore as _ <-. exact (prepare_tag _ _ _ _ _ _ Hready Htag).
  Qed.

  Lemma stored it token c w xs d after :
    path m it token c w xs d after -> tagged kind w -> tagged kind after.
  Proof.
    intros Hpath. induction Hpath as [|c w x mid d after xs last done Hread Hwrite _ IH];
      intros Htag; first done.
    exact (IH (transferred _ _ _ _ _ Hwrite (read_tag _ _ _ _ _ Hread Htag))).
  Qed.

  Lemma visible_finish c w v after :
    ArrayDrain.finish m c w (Returned v) after ->
    tagged kind w -> exists d, v = reply d /\ observe kind after (deliver_to d) = Some (items c).
  Proof.
    intros Hfinish Htag. apply (finished_result p) in Hfinish.
    change (ArrayResize.finish kind service c w = (Returned v,after)) in Hfinish.
    rewrite /ArrayResize.finish /bind in Hfinish.
    destruct (prepare kind service Trim c None w) as [[d|e] mid] eqn:Hready;
      last discriminate.
    have Hmid := prepare_tag _ _ _ _ _ _ Hready Htag.
    have [_ Hitems] := prepared _ _ _ _ _ _ _ _ Hready.
    injection Hfinish as <- <-. exists d. split; first done. rewrite -Hitems.
    exact (visible kind mid (deliver_to d) (items d) (capacity d) Hmid).
  Qed.

  Lemma output_exact it token n w v after :
    build m it token n w (Returned v) after ->
    exists d xs, v = reply d /\ observe kind after (deliver_to d) = Some xs.
  Proof.
    intros Hrun. apply chain_returned in Hrun as (c & mid & Hseed & Hloop).
    apply success in Hloop as (xs & last & seen & ready & Hpath & Hread & Hfinish).
    have Hseen := stored _ _ _ _ _ _ _ Hpath (opened _ _ _ _ Hseed).
    destruct (visible_finish _ _ _ _ Hfinish (read_tag _ _ _ _ _ Hread Hseen))
      as (d & -> & Hout).
    by exists d,(items last).
  Qed.
End Construction.

Lemma close_clear it w after n :
  release_hint (hint n) it None w after -> after = w.
Proof. by destruct it. Qed.

Lemma exact_result base f n kind src w y after :
  collect_iterator (protocol f n) kind src w (Returned y) after ->
  exact_array (observer base) kind after y = true.
Proof.
  destruct kind.
  - intros Hrun. apply chain_returned in Hrun as (dst & mid & _ & Hfill).
    apply chain_returned in Hfill as ([] & closed & Hstep & [= ->] & ->).
    apply chain_returned in Hstep as (it & seen & _ & final & Hbody & Hrelease).
    apply chain_returned in Hbody as (amount & ready & _ & Hbuild).
    have Hlast := close_clear it final closed n Hrelease. subst closed.
    destruct (output_exact ListPayload f dst (λ _, dst) (λ _, tt) _ _ _ _ _ _ Hbuild)
      as (d & xs & _ & Hout). by rewrite /= Hout.
  - intros Hrun. apply chain_returned in Hrun as (it & seen & _ & final & Hbody & Hrelease).
    apply chain_returned in Hbody as (amount & ready & _ & Hbuild).
    have Hlast := close_clear it final after n Hrelease. subst after.
    destruct (output_exact TuplePayload f Target target target _ _ _ _ _ _ Hbuild)
      as (d & xs & -> & Hout). by rewrite /= Hout.
Qed.
