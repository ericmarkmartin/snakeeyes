From Stdlib Require Import ZArith Lia ssreflect.

Inductive wait_limit := NoWait | Indefinite | Timed (nanoseconds : Z).
Record lock_request := LockRequest { limit : wait_limit; interruptible : bool }.
Inductive lock_result := LockFailed | LockAcquired | LockInterrupted.
Inductive platform_errors := NormalOperation | AllowAbnormalFailure.

Definition plain_request (waitflag : Z) :=
  LockRequest (if Z.eqb waitflag 0 then NoWait else Indefinite) false.

Definition maximum_timeout := (2 ^ 63 - 1)%Z.

(* The pthread semaphore path saturates the nanosecond conversion.
   This describes the requested wait, without a fairness guarantee. *)
Definition timed_request (microseconds intr : Z) :=
  LockRequest
    (if Z.ltb microseconds 0 then Indefinite else
     if Z.eqb microseconds 0 then NoWait else Timed (Z.min maximum_timeout (1000 * microseconds)))
    (negb (Z.eqb intr 0)).

Definition lock_code (result : lock_result) : Z :=
  match result with LockFailed => 0 | LockAcquired => 1 | LockInterrupted => 2 end.

(* The observed lock state is the one at the decision point, after
   possible interference. A successful call transfers a free lock.
   Failure and interruption leave its state unchanged. *)
Definition lock_step errors request (observed : bool) result (after : bool) :=
  match result with
  | LockAcquired => observed = false /\ after = true
  | LockFailed => after = observed /\
      (errors = AllowAbnormalFailure \/ (observed = true /\ limit request <> Indefinite))
  | LockInterrupted => after = observed /\ interruptible request = true
  end.

Definition allowed_result errors request result :=
  exists before after, lock_step errors request before result after.

Lemma plain_wait_equivalent flag :
  plain_request flag = timed_request (if Z.eqb flag 0 then 0 else -1)%Z 0.
Proof. unfold plain_request. by destruct (Z.eqb flag 0). Qed.

Lemma bounded_timeout us intr ns :
  limit (timed_request us intr) = Timed ns ->
  (0 < us /\ 0 < ns <= maximum_timeout /\ ns <= us * 1000)%Z.
Proof.
  unfold timed_request. simpl. destruct (Z.ltb us 0) eqn:Hnegative; first discriminate.
  destruct (Z.eqb us 0) eqn:Hzero; first discriminate.
  apply Z.ltb_ge in Hnegative. apply Z.eqb_neq in Hzero.
  intros [= <-]. have Hmax : (0 < maximum_timeout)%Z by vm_compute; reflexivity.
  destruct (Z.min_spec maximum_timeout (1000 * us)) as [[_ Hmin]|[_ Hmin]]; rewrite Hmin; lia.
Qed.

Lemma no_interrupt errors flag result :
  allowed_result errors (plain_request flag) result -> result <> LockInterrupted.
Proof. intros (before & after & Hstep) ->. by destruct Hstep. Qed.

Lemma blocking_success flag result :
  flag <> 0%Z -> allowed_result NormalOperation (plain_request flag) result ->
  result = LockAcquired.
Proof.
  intros Hnz (before & after & Hstep).
  unfold plain_request in Hstep. rewrite (proj2 (Z.eqb_neq _ _) Hnz) in Hstep.
  destruct result; [by destruct Hstep as [_ [H|[_ H]]]|done|by destruct Hstep].
Qed.

Lemma timed_interrupt errors us intr :
  allowed_result errors (timed_request us intr) LockInterrupted -> intr <> 0%Z.
Proof. intros (before & after & _ & Hflag) ->. done. Qed.

Lemma poll_busy errors result after :
  lock_step errors (plain_request 0) true result after -> result = LockFailed /\ after = true.
Proof. destruct result; by intros [H Hflag]. Qed.
