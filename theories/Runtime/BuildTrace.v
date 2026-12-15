From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Indexed BuildValue BuildDrain BuildCollect BuildStack BuildGroup BuildSequence.

(* A prediction concerns only the selected observations. The world
   can also change in ways that the observer does not record. *)
Section Trace.
  Context {W O E X : Type}.
  Variable log : W -> list X.
  Variable drop : O -> E -> list X.
  Variable displace : E -> E -> list X.
  Local Notation task := (effect W O E).
  Local Notation event := (api_result O E * list X)%type.

  Definition records (job : task) (t : event) :=
    forall w out after, job w out after -> out = t.1 /\ log after = log w ++ t.2.

  Fixpoint releases (e : E) (xs : list O) :=
    match xs with
    | [] => []
    | x::tail => drop x e ++ releases e tail
    end.

  (* A temporary tuple buffers successful results until the last
     callback. A secondary exception can instead trigger an immediate
     finalizer when it is displaced by the saved one. *)
  Fixpoint suffix (e : E) (held : list O) (ts : list event) :=
    match ts with
    | [] => releases e held
    | (Returned x,activity)::more => activity ++ suffix e (x::held) more
    | (Raised other,activity)::more => activity ++ displace other e ++ suffix e held more
    end.

  Fixpoint forecast (order : list O -> list O) (prefix : list O) (ts : list event) : option (E * list X) :=
    match ts with
    | [] => None
    | (Returned x,activity)::more =>
        match forecast order (x::prefix) more with
        | Some (e,events) => Some (e,activity ++ events)
        | None => None
        end
    | (Raised e,activity)::more =>
        Some (e,activity ++ suffix e [] more ++ releases e (order prefix))
    end.

  Definition failure := forecast id.

  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.

  (* These assumptions select an observer and a successful storage
     profile. Allocation failures are covered by the general group and
     drain relations and may have a different order. *)
  Record cleanup_observer : Prop := {
    silent_scratch : forall n w e fault after, scratch m n w e fault after ->
      fault = None /\ log after = log w;
    release_event : forall x w e after, release m x (Some e) w after ->
      log after = log w ++ drop x e;
    replace_event : forall other saved w after, replace other saved w after ->
      log after = log w ++ displace other saved
  }.
  Record observer : Prop := {
    silent_start : forall kind n w out after, start m kind n w out after ->
      exists key, out = Returned (key,[]) /\ log after = log w;
    cleanup_events : cleanup_observer
  }.

  Section Cleanup.
  Variable watch : cleanup_observer.

  Lemma disposal xs e w after :
    dispose m xs e w after -> log after = log w ++ releases e xs.
  Proof.
    revert w. induction xs as [|x xs IH]; intros w.
    - by intros ->; rewrite app_nil_r.
    - intros (mid & Hd & H). by rewrite (IH _ H) (release_event watch _ _ _ _ Hd) /= app_assoc.
  Qed.

  Lemma walking jobs ts :
    Forall2 records jobs ts ->
    forall e held w after, walk m replace jobs true e held w after ->
      log after = log w ++ suffix e held ts.
  Proof.
    intros H. induction H as [|job [out events] jobs ts Hj _ IH]; intros e held w after H.
    - by apply disposal.
    - destruct H as (got & mid & ready & Hcall & Hr & Hnext).
      destruct (Hj _ _ _ Hcall) as [-> Hlog]. destruct out as [x|other].
      + simpl in Hr. subst ready. by rewrite (IH _ _ _ _ Hnext) Hlog /= app_assoc.
      + by rewrite (IH _ _ _ _ Hnext) (replace_event watch other e _ _ Hr) Hlog /= !app_assoc.
  Qed.

  Lemma draining jobs ts :
    Forall2 records jobs ts ->
    forall e w final after, discard m replace jobs e w final after ->
      final = e /\ log after = log w ++ suffix e [] ts.
  Proof.
    intros H e w final after (fault & start & Hs & -> & Hwalk).
    destruct (silent_scratch watch _ _ _ _ _ Hs) as [-> Hlog].
    split; first done. by rewrite (walking _ _ H _ _ _ _ Hwalk) Hlog.
  Qed.

  (* [latest] lists initialized objects newest first. The storage
     policy determines the order in which cancellation releases them. *)
  Lemma collecting {R} (latest : R -> list O) (order : list O -> list O)
      write cancel done jobs ts :
    (forall r x w next after, write r x w next after ->
       latest next = x :: latest r /\ log after = log w) ->
    (forall r e w after, cancel r e w after ->
       log after = log w ++ releases e (order (latest r))) ->
    Forall2 records jobs ts ->
    forall r w out after e events,
      forecast order (latest r) ts = Some (e,events) ->
      collect m replace write cancel done jobs r w out after ->
      out = Raised e /\ log after = log w ++ events.
  Proof.
    intros Hstore Habort H. induction H as [|job [res activity] jobs ts Hj Htail IH];
      intros r w out after e events Hpred Hfill; first done.
    destruct Hfill as (got & mid & Hrun & Hstep).
    destruct (Hj _ _ _ Hrun) as [-> Hlog].
    destruct res as [x|original]; simpl in Hpred.
    - destruct (forecast order (x :: latest r) ts) as [[err rest]|] eqn:Hnext; last done.
      injection Hpred as -> <-. destruct Hstep as (next & written & Hwrite & Hfill).
      destruct (Hstore _ _ _ _ _ Hwrite) as [Hxs Hsame].
      rewrite -Hxs in Hnext.
      destruct (IH next written out after e rest Hnext Hfill) as [-> Hafter].
      split; first done. by rewrite Hafter Hsame Hlog app_assoc.
    - injection Hpred as -> <-. destruct Hstep as (err & cleaned & -> & Hdrain & Hcancel).
      destruct (draining _ _ Htail _ _ _ _ Hdrain) as [-> Hafter].
      split; first done. by rewrite (Habort _ _ _ _ Hcancel) Hafter Hlog !app_assoc.
  Qed.

  Theorem predict_stack apply_to jobs ts e events :
    Forall2 records jobs ts -> forecast (@rev O) [] ts = Some (e,events) ->
    records (stack m replace apply_to jobs) (Raised e,events).
  Proof.
    intros H Hpred w out after Hrun.
    refine (collecting (@rev O) (@rev O) append (dispose m) apply_to jobs ts _ _ H
      [] w out after e events Hpred Hrun).
    - intros r x mid next final [-> ->]. by rewrite rev_app_distr.
    - intros r err mid final Hcancel. rewrite rev_involutive. by apply disposal.
  Qed.

  Lemma filling kind jobs ts :
    Forall2 records jobs ts ->
    forall r w out after e events,
      failure (rev r.2) ts = Some (e,events) ->
      fill m replace (storage m kind) jobs r w out after ->
      out = Raised e /\ log after = log w ++ events.
  Proof.
    refine (collecting (λ r : cursor O, rev r.2) id put (rollback m)
      (publication (storage m kind)) jobs ts _ _).
    - intros r x mid next final [-> ->]. by rewrite /= rev_app_distr.
    - intros r err mid final Hcancel. by apply disposal.
  Qed.
  End Cleanup.

  Variable watch : observer.

  Theorem predict kind jobs ts e events :
    Forall2 records jobs ts -> failure [] ts = Some (e,events) ->
    records (group m replace (storage m kind) jobs) (Raised e,events).
  Proof.
    intros H Hpred w out after (allocated & mid & Halloc & Hfill).
    destruct (silent_start watch _ _ _ _ _ Halloc) as (key & -> & Hlog).
    destruct (filling (cleanup_events watch) kind jobs ts H (key,[]) mid out after e events Hpred Hfill) as [-> Hafter].
    split; first done. by rewrite Hafter Hlog.
  Qed.
End Trace.
