From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Language ReturnObject ReturnTrace ErrorMapping UpdateTrace
  RetryOnce RetryPop.

(* A successful read arms the handler around the first update. A
   failure there costs two steps plus capture, then the second read
   and update run in the world left by the first. The initial read
   itself is outside the scope of the handler. *)
Section Schedule.
  Context {W Id E : Type}.
  Variable read : effect W Id E.
  Variable update : Id -> effect W unit E.
  Local Notation trace := (update_trace read update).

  Definition replay_trace w k out after :=
    (∃ y, out = Returned y ∧ trace w k out after) ∨
    (∃ e mid j, k = S (S (S j)) ∧ trace w 2 (Raised e) mid ∧ trace mid j out after).

  Variable w : W.
  Hypothesis Hread : ∀ e mid, read w (Raised e) mid -> False.

  Lemma replay_exact out after :
    retry_once (update_result read update) (λ _ before fresh, fresh = before) w out after <->
    ∃ k, replay_trace w k out after.
  Proof.
    split.
    - intros [(y & -> & Hfirst)|(fresh & (e & mid & Hfirst & ->) & Hsecond)].
      + apply update_erase in Hfirst as (k & Hfirst). exists k. left. by exists y.
      + apply update_erase in Hfirst as (k & Hfirst).
        have Hk : k = 2 by inversion Hfirst; subst; [exfalso; eapply Hread; eassumption|].
        subst k. apply update_erase in Hsecond as (j & Hsecond).
        exists (S (S (S j))). right. by exists e, mid, j.
    - intros (k & [(y & -> & Hfirst)|(e & mid & j & _ & Hfirst & Hsecond)]).
      + left. exists y. split; first done. apply update_erase. by exists k.
      + right. exists mid. split; last by apply update_erase; exists j.
        exists e, mid. split; last done. apply update_erase. by exists 2.
  Qed.
End Schedule.

Section Identify.
  Context {W Id E : Type}.
  Variable identify : W -> E -> Id.
  Variable read : effect W Id E.
  Variable update : Id -> effect W unit E.

  (* Each failure is identified where it occurs. Neither a common
     exception handle across attempts nor injectivity is required. *)
  Lemma identify_replay w k out after :
    replay_trace (identify_effect identify read) (λ y, identify_effect identify (update y))
      w k out after <->
    ∃ original, out = identify_result identify after original ∧
      replay_trace read update w k original after.
  Proof.
    split.
    - intros [(y & -> & Hrun)|(e & mid & j & -> & Hfirst & Hlast)].
      + apply identify_trace in Hrun as ([z|e] & Heq & Hrun); last done.
        exists (Returned z). split; first done. left. by exists z.
      + apply identify_trace in Hfirst as ([z|err] & Heq & Hfirst); first done.
        apply identify_trace in Hlast as (original & -> & Hlast).
        exists original. split; first done. right. by exists err, mid, j.
    - intros (original & -> & [(y & -> & Hrun)|(e & mid & j & -> & Hfirst & Hlast)]).
      + left. exists y. split; first done. apply identify_trace. by exists (Returned y).
      + right. exists (identify mid e), mid, j. split; first done.
        split; apply identify_trace; [by exists (Raised e)|by exists original].
  Qed.
End Identify.

Section Machine.
  Context {W Id Slot : Type}.
  Variable m : runtime_model W Id Slot Z.
  Variable n : Z.
  Variable x : Id.
  Local Notation read := (read_payload m n x).
  Local Notation change := (invoke_callback m n x).
  Local Notation trace := (update_trace read (λ _ : Id, change)).
  Local Notation entry j handler :=
    (BindItem j n (guarded_call n (S j) (ReturnObject 0) handler)).
  Local Notation attempt xs j handler :=
    (object_steps m (Running xs (entry j handler))).
  Local Notation rejected xs y e handler :=
    (object_steps m (resume_call (y::xs) (ReturnObject 0) handler (Raised e))).

  Local Lemma guarded_steps xs j handler w k out after :
    xs !! j = Some x ->
    attempt xs j handler w None k out after <->
    (∃ e, k = 1 ∧ out = Raised e ∧ read w (Raised e) after) ∨
    (∃ y, out = Returned y ∧ trace w k out after) ∨
    (∃ y mid e last count, k = S (S count) ∧ read w (Returned y) mid ∧
       change mid (Raised e) last ∧ rejected xs y e handler last (Some e) count out after).
  Proof.
    intros Hj. rewrite (read_steps m xs j x _ _ _ _ _ _ Hj).
    have Hnext (y : Id) : (y::xs) !! S j = Some x by done.
    have Hsuccess (y : Id) : resume_call (y::xs) (ReturnObject 0) handler (Returned tt) =
        Running (y::xs) (ReturnObject 0) by destruct handler.
    split.
    - intros (a & [y|e] & mid & -> & Hread & Hstep); last first.
      { left. apply stopped_error in Hstep as (-> & -> & ->). by exists e. }
      apply (invoke_steps m _ _ _ _ _ _ _ _ _ _ (Hnext y)) in Hstep as
        (b & [[]|e] & last & -> & Hcall & Htail).
      + right. left. rewrite Hsuccess in Htail.
        apply (publish_steps m _ _ y) in Htail as (-> & -> & ->); last done.
        exists y. split; first done. by eapply UpdateReturned with mid.
      + right. right. by exists y, mid, e, last, b.
    - intros [(e & -> & -> & Herr)|[(y & -> & Hrun)|
        (y & mid & e & last & b & -> & Hread & Hcall & Htail)]].
      + exists 0, (Raised e), after. split; first done. split; first done. by apply stopped_error.
      + inversion Hrun as [| |z mid last Hread Hcall]; subst.
        exists 3, (Returned y), mid. split; first done. split; first done.
        apply (invoke_steps m _ _ _ _ _ _ _ _ _ _ (Hnext y)).
        exists 2, (Returned tt), after. split; first done. split; first done.
        rewrite Hsuccess. by apply (publish_steps m _ _ y).
      + exists (S b), (Returned y), mid. split; first done. split; first done.
        apply (invoke_steps m _ _ _ _ _ _ _ _ _ _ (Hnext y)).
        by exists b, (Raised e), last.
  Qed.

  Lemma unguarded_update xs j w k out after :
    xs !! j = Some x ->
    attempt xs j None w None k out after <-> trace w k out after.
  Proof.
    intros Hj. rewrite (guarded_steps xs j _ _ _ _ _ Hj). split.
    - intros [(e & -> & -> & Herr)|[(_ & _ & Hrun)|
        (y & mid & e & last & b & -> & Hread & Hcall & Htail)]]; first by constructor.
      + done.
      + apply stopped_error in Htail as (-> & -> & ->). by eapply UpdateFailed with y mid.
    - intros Hrun. inversion Hrun as [e last Herr|y mid e last Hread Hcall|y mid last Hread Hcall];
        subst.
      + left. by exists e.
      + right. right. exists y, mid, e, after, 0. split; first done.
        split; first done. split; first done. by apply stopped_error.
      + right. left. by exists y.
  Qed.

  Theorem replay_steps w k out after :
    (∀ e mid, read w (Raised e) mid -> False) ->
    object_steps m (Running [x] (retry_pop n)) w None k out after <->
    replay_trace read (λ _ : Id, change) w k out after.
  Proof.
    intros Hhit. rewrite (guarded_steps [x] 0 (Some (entry 2 None)) _ _ _ _ eq_refl).
    split.
    - intros [(e & _ & _ & Herr)|[Hok|(y & mid & e & last & b & -> & Hread & Hcall & Htail)]].
      + by exfalso; eapply Hhit.
      + by left.
      + apply capture_steps in Htail as (j & -> & Hnext).
        right. exists e, last, j. split; first done. split; first by eapply UpdateFailed with y mid.
        by apply (unguarded_update [e;y;x] 2 _ _ _ _ eq_refl) in Hnext.
    - intros [Hok|(e & last & j & -> & Hrun & Hnext)]; first by right; left.
      inversion Hrun as [|y mid err final Hread Hcall|]; subst.
      right. right. exists y, mid, e, last, (S j).
      split; first done. split; first done. split; first done.
      apply capture_steps. exists j. split; first done.
      by apply (unguarded_update [e;y;x] 2 _ _ _ _ eq_refl).
  Qed.
End Machine.

(* If every unsuccessful update restores the starting world, the same
   one-attempt classification applies at both visits. The final error
   comes from the last attempt, and may differ from the captured one. *)
Section Restored.
  Context {W Id E : Type}.
  Variable read : effect W Id E.
  Variable update : Id -> effect W unit E.
  Variable w : W.
  Variable y : Id.
  Variable changed : W.
  Variable failure : E -> Prop.

  Definition attempt_exit (k : nat) (out : api_result Id E) after :=
    (k = 4 ∧ out = Returned y ∧ after = changed) ∨
    (∃ e, failure e ∧ k = 2 ∧ out = Raised e ∧ after = w).

  Definition replay_exit (k : nat) (out : api_result Id E) after :=
    (k = 4 ∧ out = Returned y ∧ after = changed) ∨
    (∃ e, failure e ∧
      ((k = 7 ∧ out = Returned y ∧ after = changed) ∨
       (∃ last, failure last ∧ k = 5 ∧ out = Raised last ∧ after = w))).

  Lemma replay_outcomes :
    (∀ k out after, update_trace read update w k out after -> attempt_exit k out after) ->
    ∀ k out after, replay_trace read update w k out after -> replay_exit k out after.
  Proof.
    intros Hfirst k out after [(z & -> & Hrun)|(e & mid & j & -> & Hrun & Hnext)].
    - apply Hfirst in Hrun as [Hok|(err & _ & _ & Hbad & _)]; first by left. done.
    - apply Hfirst in Hrun as [[Hbad _]|(err & Herr & _ & _ & ->)]; first done.
      right. exists err. split; first done. apply Hfirst in Hnext as
        [(-> & -> & ->)|(last & Hlast & -> & -> & ->)]; first by left.
      right. by exists last.
  Qed.

  Lemma replay_realize :
    (∀ k out after, attempt_exit k out after -> update_trace read update w k out after) ->
    ∀ k out after, replay_exit k out after -> replay_trace read update w k out after.
  Proof.
    intros Hrun k out after [(-> & -> & ->)|(e & He & Hlast)].
    - left. exists y. split; first done. apply Hrun. by left.
    - have Hfirst : update_trace read update w 2 (Raised e) w.
      { apply Hrun. right. by exists e. }
      right. destruct Hlast as [(-> & -> & ->)|(last & Hfail & -> & -> & ->)].
      + exists e, w, 4. split; first done. split; first done. apply Hrun. by left.
      + exists e, w, 2. split; first done. split; first done. apply Hrun. right. by exists last.
  Qed.
End Restored.
