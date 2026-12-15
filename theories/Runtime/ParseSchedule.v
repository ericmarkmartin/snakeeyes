From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ParseArgs ParseUnits.

(* A stable keyword table determines which input goes to each unit
   and the first lookup or binding error, if any. This schedule is
   logical evidence. The implementation can look up the next argument
   only when the preceding conversion succeeded. *)
Fixpoint mask {O} (items : list (option O)) : list bool :=
  match items with
  | [] => []
  | Some _::xs => true :: mask xs
  | None::xs => false :: mask xs
  end.

Fixpoint inputs {O} (items : list (option O)) : list O :=
  match items with
  | [] => []
  | Some x::xs => x :: inputs xs
  | None::xs => inputs xs
  end.

(* Remove the holes in the prefix. Keep the trailing units so a
   short schedule leaves their destinations untouched. *)
Fixpoint select {A} (flags : list bool) (us : list A) : list A :=
  match flags,us with
  | true::bs,a::rest => a :: select bs rest
  | false::bs,_::rest => select bs rest
  | _,_ => us
  end.

Fixpoint restore {A} (flags : list bool) (blank : A) (ys : list A) : list A :=
  match flags with
  | false::bs => blank :: restore bs blank ys
  | true::bs =>
      match ys with [] => [] | y::rest => y :: restore bs blank rest end
  | [] => ys
  end.

Lemma mask_length {O} (items : list (option O)) : length (mask items) = length items.
Proof. induction items as [|[x|] items IH]; simpl; congruence. Qed.

Lemma select_length {A D} flags (us : list A) (ds : list D) :
  length us = length ds -> length (select flags us) = length (select flags ds).
Proof.
  revert us ds. induction flags as [|[] flags IH]; intros [|a us] [|d ds] H;
    simpl in *; try done; injection H as H; rewrite (IH _ _ H); done.
Qed.

Lemma input_bound {A O} (us : list A) (items : list (option O)) :
  length items <= length us ->
  length (inputs items) <= length (select (mask items) us).
Proof.
  revert us. induction items as [|[x|] items IH]; intros [|a us] H; simpl in *; try lia;
    specialize (IH us ltac:(lia)); lia.
Qed.

Lemma restore_length {A Y} flags (us : list A) (ys : list Y) blank :
  length flags <= length us -> length ys = length (select flags us) ->
  length (restore flags blank ys) = length us.
Proof.
  revert us ys. induction flags as [|[] flags IH]; intros [|a us] ys Hle Hlen; simpl in *; try lia.
  - destruct ys as [|y ys]; simpl in *; first lia.
    rewrite (IH us ys); lia.
  - rewrite (IH us ys); lia.
Qed.

Lemma inputs_full {O} (xs : list O) : inputs (Some <$> xs) = xs.
Proof. induction xs as [|x xs IH]; first done. by rewrite fmap_cons /= IH. Qed.

Lemma select_full {O A} (xs : list O) (us : list A) :
  select (mask (Some <$> xs)) us = us.
Proof.
  revert us. induction xs as [|x xs IH]; intros [|a us]; try done. by rewrite fmap_cons /= IH.
Qed.

Lemma restore_full {O A} (xs : list O) blank (ys : list A) :
  restore (mask (Some <$> xs)) blank ys = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; try done. by rewrite fmap_cons /= IH.
Qed.

Section Schedule.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Variable diagnose : problem -> W -> E -> W -> Prop.
  Variable us : list A.

  (* The current error takes precedence. A deferred diagnostic runs
     in the world after the conversions, before registered cleanups. *)
  Definition settle (last : api_result unit problem) (seen : api_result unit E) : effect W unit E :=
    match seen,last with
    | Raised e,_ => λ w out after, out = Raised e /\ after = w
    | Returned _,Raised why => reject (diagnose why)
    | Returned _,Returned _ => succeed tt
    end.

  Definition schedule_safe permit (plan : report O problem) w :=
    safe_scan m permit (select (mask (writes plan)) us) (inputs (writes plan)) w.

  Definition scheduled (plan : report O problem) w r after :=
    let flags := mask (writes plan) in
    exists progress seen ready out failed,
      scan m (select flags us) (inputs (writes plan)) w progress seen ready /\
      settle (status plan) seen ready out failed /\
      complete m us (restore flags Skipped progress) out failed after /\
      r = finished (restore flags Skipped progress) out.

  Lemma dense xs w r after :
    scheduled (accepted xs) w r after <-> convert_all m us xs w r after.
  Proof.
    rewrite /scheduled /accepted /= select_full inputs_full. split.
    - intros (ps & [[]|e] & mid & out & failed & H & [-> ->] & Hfin & ->);
        rewrite restore_full in Hfin *.
      + by exists ps,(Returned tt),mid.
      + by exists ps,(Raised e),mid.
    - intros (ps & out & mid & H & Hfin & ->).
      exists ps,out,mid,out,mid. rewrite restore_full. by destruct out as [[]|e].
  Qed.

  Lemma scheduled_length plan w r after :
    length (writes plan) <= length us -> scheduled plan w r after ->
    length (outputs r) = length us.
  Proof.
    intros Hle (ps & seen & ready & out & failed & H & _ & _ & ->).
    rewrite /= length_fmap. apply restore_length; first by rewrite mask_length.
    by apply (scan_length _ _ _ _ _ _ _ H).
  Qed.

  Lemma empty_diagnostic why w r after :
    scheduled (rejected why) w r after <->
      exists e, diagnose why w e after /\ r = before_first (length us) e.
  Proof.
    have Hskip (e : E) mid :
      reclaim m us (repeat Skipped (length us)) e mid after <-> after = mid.
    { by induction us. }
    have Hblank e :
      finished (repeat (@Skipped Y) (length us)) (Raised e) =
      @before_first Y E (length us) e.
    { rewrite /finished /before_first. f_equal. generalize (length us).
      intros n. induction n as [|n IH]; first done.
      cbn [repeat]. by rewrite fmap_cons IH. }
    split.
    - intros (ps & seen & ready & out & failed & H & Hlate & Hd & ->).
      inversion H; subst. destruct Hlate as (e & -> & He).
      apply Hskip in Hd. subst. exists e. split; first done. by apply Hblank.
    - intros (e & He & ->).
      exists (repeat Skipped (length us)),(Returned tt),w,(Raised e),after.
      split; first constructor. split; first by exists e.
      split; [by apply Hskip|by symmetry; apply Hblank].
  Qed.
End Schedule.
