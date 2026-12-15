From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs ParseArgs ParseUnits ParsePair ParseEncoded.
Local Open Scope Z_scope.

(* In et#es# a bytes input is copied, then a non-Unicode input
   fails. An allocation or capacity failure stops the first conversion
   even earlier. Separate those paths including both size cells. *)
Definition early (partial : option write) {E} (e : E) :=
  Answer [initial (FailedAt partial);Unchanged] (Raised e).
Definition late mode data {E} (e : E) :=
  Answer [keep_or_drop (Placed data) (fresh mode);Refused] (Raised e).

Section Pair.
  Context {W O E : Type}.
  Variable m : encoding_model W O E.
  Local Notation parser := (encoded m).

  Definition rejects_second b y mode data w r after :=
    exists e, r = late mode data e /\ raise m (WrongInput (accepts b)) y w e after.

  Definition trace mode b x y data w r after :=
    exists ready, release m x w ready /\
      match decide_copy mode data with
      | Reject why => exists e, r = early None e /\ raise m why x ready e after
      | CopyFresh =>
          (allocation m w (needed data) false /\
            exists e, r = early (Some Cleared) e /\ raise m NoMemory x ready e after) \/
          (allocation m w (needed data) true /\ rejects_second b y mode data ready r after)
      | CopyInPlace => rejects_second b y mode data ready r after
      end.

  Lemma first_failed a b x y w data partial e after :
    route m a x w = Raw data ->
    convert m a x w (Raised (partial,e)) after ->
    trace (target a) b x y data w (early partial e) after.
  Proof.
    intros Hr. rewrite (raw_input m a x w data Hr).
    intros [_ (ready & Hd & H)]. exists ready. split; first done.
    destruct (decide_copy _ _).
    - destruct H as (err & [= -> ->] & Hraise). by exists err.
    - destruct H as [He _]. discriminate.
    - destruct H as ([] & Ha & H); first by destruct H as [He _].
      destruct H as (err & [= -> ->] & Hraise). left. split; first done. by exists err.
  Qed.

  Lemma first_succeeded a x w data v b mid :
    route m a x w = Raw data ->
    convert m a x w (Returned (v,b)) mid ->
    v = Placed data /\ b = fresh (target a) /\ release m x w mid /\
    match decide_copy (target a) data with
    | Reject _ => False
    | CopyInPlace => True
    | CopyFresh => allocation m w (needed data) true
    end.
  Proof.
    intros Hr. rewrite (raw_input m a x w data Hr).
    intros [_ (ready & Hd & H)]. destruct (decide_copy _ _).
    - destruct H as (err & He & _). discriminate.
    - by destruct H as [[= -> ->] ->].
    - destruct H as ([] & Ha & H); last by destruct H as (err & He & _).
      by destruct H as [[= -> ->] ->].
  Qed.

  Lemma late_trace a b x y w data ready e after :
    route m a x w = Raw data -> route m b y ready = Invalid ->
    needed data <= limit m ->
    release m x w ready ->
    match decide_copy (target a) data with
    | CopyFresh => allocation m w (needed data) true
    | CopyInPlace => True
    | Reject _ => False
    end ->
    raise m (WrongInput (accepts b)) y ready e after ->
    convert_all parser [a;b] [x;y] w (late (target a) data e) after.
  Proof.
    intros Hr Hb Hlen Hdrop Hok Hraise.
    have Hfirst : convert m a x w (successful (target a) data) ready.
    { rewrite (raw_input m a x w data Hr). split; first done.
      exists ready. split; first done. destruct (decide_copy _ _); try done.
      by exists true. }
    have Hsecond : convert m b y ready (failed None e) after.
    { apply rejected; first done. by exists e. }
    exists [Wrote (Placed data) (fresh (target a));FailedAt None],(Raised e),after.
    split; first by econstructor; [exact Hfirst|constructor].
    rewrite /late. destruct (fresh (target a)) eqn:Hfresh; last done.
    split; last done. exists after. split; last done.
    split; first done. split; last done. by exists data.
  Qed.

  Theorem raw_then_invalid a b x y w data r after :
    route m a x w = Raw data ->
    needed data <= limit m ->
    (forall ready, release m x w ready -> route m b y ready = Invalid) ->
    convert_all parser [a;b] [x;y] w r after <-> trace (target a) b x y data w r after.
  Proof.
    intros Hr Hlen Hbad. split.
    - intros (steps & out & failed_at & Hscan & Hfinish & ->).
      inversion Hscan as [|? ? ? ? ? partial e ? Ha|? ? ? ? ? v reg mid ? ? ? Ha Hrest]; subst.
      + simpl in Hfinish. subst. by apply (first_failed a b x y _ data _ _ _ Hr).
      + destruct (first_succeeded _ _ _ _ _ _ _ Hr Ha) as (-> & -> & Hdrop & Hok).
        inversion Hrest as [|? ? ? ? ? written e ? Hb|? ? ? ? ? u k ? ? ? ? Hb Htail]; subst;
          apply (rejected m _ _ _ _ _ (Hbad _ Hdrop)) in Hb as (err & He & Hraise);
          try discriminate.
        injection He as -> ->.
        have Heq : after = failed_at.
        { cbn [complete reclaim] in Hfinish.
          destruct (fresh _) eqn:Hreg; last done.
          destruct Hfinish as (last & (_ & _ & ->) & ->). done. }
        subst after.
        have Hlate : rejects_second b y (target a) data mid
          (finished [Wrote (Placed data) (fresh (target a));FailedAt None] (Raised err)) failed_at.
        { exists err. split; last done. rewrite /late. by destruct (fresh _). }
        exists mid. split; first done. destruct (decide_copy _ _); try done. by right.
    - intros (ready & Hd & H).
      have Hlater := late_trace a b x y w data ready.
      destruct (decide_copy (target a) data) eqn:Hplan.
      + destruct H as (e & -> & Hraise).
        exists [FailedAt None;Skipped],(Raised e),after.
        split; last done. constructor. cbn [advance encoded].
        rewrite (raw_input m a x w data Hr). split; first done. exists ready.
        rewrite Hplan. split; first done. by exists e.
      + destruct H as (e & -> & Hraise).
        by apply (Hlater e after Hr (Hbad _ Hd) Hlen Hd).
      + destruct H as [[Halloc (e & -> & Hraise)]|[Halloc (e & -> & Hraise)]].
        * exists [FailedAt (Some Cleared);Skipped],(Raised e),after.
          split; last done. constructor. cbn [advance encoded].
          rewrite (raw_input m a x w data Hr). split; first done. exists ready.
          split; first done. rewrite Hplan. exists false. split; first done. by exists e.
        * by apply (Hlater e after Hr (Hbad _ Hd) Hlen Hd).
  Qed.

  Lemma trace_error mode b x y data w r after :
    trace mode b x y data w r after -> exists e, outcome r = Raised e.
  Proof.
    intros (ready & Hd & H). destruct (decide_copy _ _).
    - destruct H as (e & -> & _). by exists e.
    - destruct H as (e & -> & _). by exists e.
    - destruct H as [[_ (e & -> & _)]|[_ (e & -> & _)]]; by exists e.
  Qed.
End Pair.
