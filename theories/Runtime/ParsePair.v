From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ParseUnits.

(* The first conversion may have registered cleanup. The second can
   stop after a partial write. Keep the world at the error separate
   from the world after the first unit's cleanup. *)
Section Pair.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.

  Definition keep_or_drop (first : Y) (registered : bool) :=
    if registered then Disposed first else Stored first.

  Lemma second_rejected a b x y w first registered mid written
      (cause : E -> W -> Prop) r after :
    (forall out ready, advance m a x w out ready ->
      out = Returned (first,registered) /\ ready = mid) ->
    (forall out failed, advance m b y mid out failed ->
      exists e, out = Raised (written,e) /\ cause e failed) ->
    convert_all m [a;b] [x;y] w r after ->
    exists e failed,
      r = Answer [keep_or_drop first registered;initial (FailedAt written)] (Raised e) /\
      cause e failed /\
      if registered then dispose m a first e failed after else after = failed.
  Proof.
    intros Hfirst Hsecond (steps & out & ready & Hscan & Hfinish & ->).
    inversion Hscan as [|? ? ? ? ? ? ? ? Ha|? ? ? ? ? u k ? ? ? ? Ha Hrest]; subst;
      destruct (Hfirst _ _ Ha) as [Heq He]; try discriminate.
    injection Heq as -> ->. subst.
    inversion Hrest as [|? ? ? ? ? ? ? ? Hb|? ? ? ? ? v l ? ? ? ? Hb Htail]; subst;
      destruct (Hsecond _ _ Hb) as (fault & Heq & Herr); try discriminate.
    injection Heq as -> ->.
    exists fault, ready. destruct registered; simpl in *; last done.
    destruct Hfinish as (last & Hdrop & ->). done.
  Qed.

  Lemma first_rejected a b x y w written (cause : E -> W -> Prop) r after :
    (forall out failed, advance m a x w out failed ->
      exists e, out = Raised (written,e) /\ cause e failed) ->
    convert_all m [a;b] [x;y] w r after ->
    exists e, r = Answer [initial (FailedAt written); Unchanged] (Raised e) /\ cause e after.
  Proof.
    intros Hfirst (steps & out & ready & Hscan & Hfinish & ->).
    inversion Hscan as [|? ? ? ? ? ? ? ? Ha|? ? ? ? ? u k ? ? ? ? Ha Hrest]; subst;
      destruct (Hfirst _ _ Ha) as (fault & Heq & Herr); try discriminate.
    injection Heq as -> ->. simpl in Hfinish. subst. by exists fault.
  Qed.

  Lemma both_steps a b x y w first reg mid second reg' last r after :
    (forall out ready, advance m a x w out ready ->
      out = Returned (first,reg) /\ ready = mid) ->
    (forall out ready, advance m b y mid out ready ->
      out = Returned (second,reg') /\ ready = last) ->
    convert_all m [a;b] [x;y] w r after ->
    r = Answer [Stored first; Stored second] (Returned tt) /\ after = last /\
    advance m a x w (Returned (first,reg)) mid /\
    advance m b y mid (Returned (second,reg')) last.
  Proof.
    intros Hfirst Hsecond (steps & out & ready & Hscan & Hfinish & ->).
    inversion Hscan as [|? ? ? ? ? ? ? ? Ha|? ? ? ? ? u k ? ? ? ? Ha Hrest]; subst;
      destruct (Hfirst _ _ Ha) as [Heq He]; try discriminate.
    injection Heq as -> ->. subst.
    inversion Hrest as [|? ? ? ? ? ? ? ? Hb|? ? ? ? ? v l ? ? ? ? Hb Htail]; subst;
      destruct (Hsecond _ _ Hb) as [Heq He]; try discriminate.
    injection Heq as -> ->. subst. inversion Htail; subst. by destruct reg, reg'.
  Qed.

  Lemma both_stored a b x y w first reg mid second reg' last r after :
    (forall out ready, advance m a x w out ready ->
      out = Returned (first,reg) /\ ready = mid) ->
    (forall out ready, advance m b y mid out ready ->
      out = Returned (second,reg') /\ ready = last) ->
    convert_all m [a;b] [x;y] w r after ->
    r = Answer [Stored first; Stored second] (Returned tt) /\ after = last.
  Proof.
    intros Ha Hb Hrun.
    destruct (both_steps a b x y w first reg mid second reg' last r after Ha Hb Hrun)
      as (-> & -> & _). done.
  Qed.
End Pair.
