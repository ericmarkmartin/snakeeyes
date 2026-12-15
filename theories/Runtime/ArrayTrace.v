From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Runtime Require Import EffectLoop.
From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import ArrayDrain.
Import ListNotations.

(* The trace records one occurrence for each item successfully transferred
   to storage. It preserves order and multiplicities, including self aliases. *)
Section Paths.
  Context {W O M N C A E : Type}.
  Variable m : array_worker W O M N C A E.
  Variable it : O.
  Variable token : M.
  Local Notation next := (read m it token).
  Local Notation advance := (step m it token).
  Local Notation loop := (drain m it token).
  Implicit Types (w mid after : W) (c d : C) (x : O) (e : E).

  Inductive path : C -> W -> list O -> C -> W -> Prop :=
  | Empty c w : path c w [] c w
  | Push c w x mid d after xs last done :
      next w (Returned (Some x)) mid -> store m c x mid (Returned d) after ->
      path d after xs last done -> path c w (x :: xs) last done.

  Lemma run_prefix c w xs d mid out after :
    path c w xs d mid -> loop d mid out after -> loop c w out after.
  Proof.
    intros Hpath Hrun. induction Hpath; first done.
    eapply Advance; [eapply Yield; eassumption|by apply IHHpath].
  Qed.

  Lemma success c w v after :
    loop c w (Returned v) after <->
    exists xs d before mid, path c w xs d before /\
      next before (Returned None) mid /\ finish m d mid (Returned v) after.
  Proof.
    split.
    - intros Hrun. remember (Returned v) as out eqn:Hout.
      induction Hrun as [c w d mid out after Hstep Htail IH|c w a after Hstep|];
        last discriminate.
      + destruct (IH Hout) as (xs & last & first & ready & Hpath & Hread & Hdone).
        apply accepted in Hstep as (x & seen & Hnext & Hstore).
        exists (x :: xs),last,first,ready. split; last done. eapply Push; eassumption.
      + injection Hout as ->. inversion Hstep; subst.
        exists [],c,w,mid. split; [constructor|done].
    - intros (xs & d & before & mid & Hpath & Hread & Hdone).
      eapply run_prefix; first exact Hpath. apply Finish. eapply Exhausted; eassumption.
  Qed.

  Definition terminal c w e after :=
    (exists mid, next w (Raised e) mid /\ cancel m c e mid after) \/
    (exists x mid, next w (Returned (Some x)) mid /\ store m c x mid (Raised e) after) \/
    (exists mid, next w (Returned None) mid /\ finish m c mid (Raised e) after).

  Lemma terminal_step c w e after :
    advance c w (Raised e) after <-> terminal c w e after.
  Proof.
    split.
    - intros H. inversion H; subst; unfold terminal; eauto 7.
    - intros [(mid & Hread & Hcancel)|[(x & mid & Hread & Hstore)|(mid & Hread & Hfinish)]].
      + eapply ReadError; eassumption.
      + eapply StoreError; eassumption.
      + eapply FinishError; eassumption.
  Qed.

  Lemma failure c w e after :
    loop c w (Raised e) after <->
    exists xs d mid, path c w xs d mid /\ terminal d mid e after.
  Proof.
    split.
    - intros Hrun. remember (Raised e) as out eqn:Hout.
      induction Hrun as [c w d mid out after Hstep Htail IH| |c w err after Hstep];
        try discriminate.
      + destruct (IH Hout) as (xs & last & first & Hpath & Hfailure).
        apply accepted in Hstep as (x & seen & Hnext & Hstore).
        exists (x :: xs),last,first. split; last done. eapply Push; eassumption.
      + injection Hout as ->. exists [],c,w. split; [constructor|by apply terminal_step].
    - intros (xs & d & mid & Hpath & Hfailure).
      eapply run_prefix; first exact Hpath. apply Fail. by apply terminal_step.
  Qed.

  Variable contents : C -> list O.
  Hypothesis Hpush : forall c x w d after,
    store m c x w (Returned d) after -> contents d = contents c ++ [x].

  Lemma prefix_contents c w xs d after :
    path c w xs d after -> contents d = contents c ++ xs.
  Proof.
    intros Hpath. induction Hpath.
    - by rewrite app_nil_r.
    - rewrite IHHpath (Hpush _ _ _ _ _ H0) -app_assoc. done.
  Qed.

  (* Exact final contents follow from the initialized prefix, regardless
     of whether the original estimate was accurate. *)
  Lemma materialized n w v after (contains : W -> A -> list O -> Prop) :
    (forall c mid, seed m n w (Returned c) mid -> contents c = []) ->
    (forall c mid, finish m c mid (Returned v) after -> contains after v (contents c)) ->
    build m it token n w (Returned v) after ->
    exists c mid xs d before ready, seed m n w (Returned c) mid /\
      path c mid xs d before /\ next before (Returned None) ready /\
      finish m d ready (Returned v) after /\ contains after v xs.
  Proof.
    intros Hseed Hfinish Hrun. apply chain_returned in Hrun as (c & mid & Hstart & Hloop).
    apply success in Hloop as (xs & d & before & ready & Hpath & Hread & Hfinal).
    exists c,mid,xs,d,before,ready. repeat split; try done.
    have Hshape := Hfinish _ _ Hfinal.
    by rewrite (prefix_contents _ _ _ _ _ Hpath) (Hseed _ _ Hstart) in Hshape.
  Qed.
End Paths.

Section Exact.
  Context {W O M N C A E : Type}.
  Variable m : array_worker W O M N C A E.
  Variable it : O.
  Variable token : M.
  Local Notation next := (read m it token).
  Local Notation advance := (step m it token).
  Local Notation loop := (drain m it token).
  Implicit Types (w mid after : W) (c d : C) (x : O) (e : E).

  Lemma yielded c w x mid d after out last :
    effect_at next w (Returned (Some x)) mid ->
    effect_at (store m c x) mid (Returned d) after ->
    effect_at (loop d) after out last -> effect_at (loop c) w out last.
  Proof.
    intros Hread Hstore Htail r done.
    have Hstep : effect_at (advance c) w (Returned (inl d)) after.
    { intros response final. split.
      - intros H. inversion H; subst;
          match goal with Hn : next _ _ _ |- _ =>
            apply Hread in Hn as [He ->]; try discriminate; injection He as -> end;
          match goal with Hp : store m _ _ _ _ _ |- _ =>
            apply Hstore in Hp as [He ->]; try discriminate; injection He as -> end.
        done.
      - intros [-> ->]. eapply Yield; [by apply Hread|by apply Hstore]. }
    rewrite /drain (iterate_at _ _ _ _ _ Hstep). apply Htail.
  Qed.

  Lemma exhausted c w mid out after :
    effect_at next w (Returned None) mid -> effect_at (finish m c) mid out after ->
    effect_at (loop c) w out after.
  Proof.
    intros Hread Hfinish. set decision :=
      match out with Returned v => Returned (@inr C _ v) | Raised e => Raised e end.
    have Hstep : effect_at (advance c) w decision after.
    { intros response final. split.
      - intros H. inversion H; subst;
          match goal with Hn : next _ _ _ |- _ =>
            apply Hread in Hn as [He ->]; try discriminate end;
          match goal with Hf : finish m _ _ _ _ |- _ =>
            apply Hfinish in Hf as [<- ->] end; done.
      - intros [-> ->]. destruct out as [v|e].
        + eapply Exhausted; [by apply Hread|by apply Hfinish].
        + eapply FinishError; [by apply Hread|by apply Hfinish]. }
    intros response final. rewrite /drain (iterate_at _ _ _ _ _ Hstep).
    by destruct out.
  Qed.

  Lemma read_error c w e mid after :
    effect_at next w (Raised e) mid ->
    (forall done, cancel m c e mid done <-> done = after) ->
    effect_at (loop c) w (Raised e) after.
  Proof.
    intros Hread Hcancel r last.
    have Hstep : effect_at (advance c) w (Raised e) after.
    { intros response final. split.
      - intros H. inversion H; subst;
          match goal with Hn : next _ _ _ |- _ =>
            apply Hread in Hn as [He ->]; try discriminate; injection He as -> end.
        split; first done. by apply Hcancel.
      - intros [-> ->]. eapply ReadError; [by apply Hread|by apply Hcancel]. }
    exact (iterate_at _ _ _ _ _ Hstep _ _).
  Qed.

  Lemma write_error c w x mid e after :
    effect_at next w (Returned (Some x)) mid ->
    effect_at (store m c x) mid (Raised e) after ->
    effect_at (loop c) w (Raised e) after.
  Proof.
    intros Hread Hstore r last.
    have Hstep : effect_at (advance c) w (Raised e) after.
    { intros response final. split.
      - intros H. inversion H; subst;
          match goal with Hn : next _ _ _ |- _ =>
            apply Hread in Hn as [He ->]; try discriminate; injection He as -> end;
          match goal with Hp : store m _ _ _ _ _ |- _ =>
            apply Hstore in Hp as [He ->]; try discriminate; injection He as -> end.
        done.
      - intros [-> ->]. eapply StoreError; [by apply Hread|by apply Hstore]. }
    exact (iterate_at _ _ _ _ _ Hstep _ _).
  Qed.
End Exact.
