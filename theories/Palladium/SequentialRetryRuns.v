From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Exception RetryOnce.
From SnakeEyes.Palladium Require Import Lockstep SequentialRuns SequentialRetry.

Section Executions.
  Context {T W A E : Type}.
  Variable inner : sequential T (api_result A E) (W * option E).
  Variable start : T.
  Variable release : E -> W -> W -> Prop.
  Local Notation m := (retry_sequence inner start release).
  Local Notation run := (completes_in m).
  Local Notation attempt n w r u := (completes_in inner n start (w,None) r (u,pending (r : api_result A E))).
  Local Notation term := (run_attempt inner).
  Local Notation entry := (start_retry inner start).

  Lemma last_attempt n w out τ :
    run n (term false start) (w,None) out τ <->
    completes_in inner n start (w,None) out τ.
  Proof.
    rewrite (completes_bind inner m _ (attempt_context _ _ _ false)). split.
    - intros (r & υ & k & l & -> & Hrun & Hfinish). rewrite attempt_end in Hfinish.
      apply (completes_value m) in Hfinish as [-> [-> ->]]. by rewrite Nat.add_0_r.
    - intros Hrun. exists out, τ, n, 0. split; first by rewrite Nat.add_0_r.
      split; first done. rewrite attempt_end. constructor.
  Qed.

  Lemma cleanup_attempt n w err out τ :
    run n ClearAttempt (w,err) out τ <->
      ∃ u l, n = S l ∧ clear_effect release err w u ∧
        completes_in inner l start (u,None) out τ.
  Proof.
    split.
    - destruct n as [|n]; first by inversion 1.
      intros (q & s & Hmove & Hrest)%completes_more.
      change (retry_advance inner start release ClearAttempt (w,err) q s) in Hmove.
      inversion Hmove; subst. apply last_attempt in Hrest. by do 2 eexists.
    - intros (u & l & -> & Hclear & Hlast). apply completes_more.
      exists (term false start),(u,None). split; [by apply StepClear|by apply last_attempt].
  Qed.

  (* The machine must actually leave its indicator in agreement with
     the reported exception. This follows from stack return steps. *)
  Hypothesis Hpending : ∀ n w r u err,
    completes_in inner n start (w,None) r (u,err) -> err = pending r.

  Theorem retry_cost n w out u :
    run n entry (w,None) out (u,pending out) <->
      (∃ x, out = Returned x ∧ attempt n w out u) ∨
      ∃ k l e mid next, n = k + S l ∧ attempt k w (Raised e) mid ∧
        release e mid next ∧ attempt l next out u.
  Proof.
    rewrite /start_retry (completes_bind inner m _ (attempt_context _ _ _ true)).
    split.
    - intros ([x|e] & [mid err] & k & l & -> & Hrun & Hrest);
        rewrite attempt_end in Hrest.
      + apply (completes_value m) in Hrest as [-> [<- [= -> ->]]]. rewrite Nat.add_0_r.
        left. by exists x.
      + have Hpending' := Hpending _ _ _ _ _ Hrun. subst err.
        apply cleanup_attempt in Hrest as (next & j & -> & Hclear & Hnext).
        right. by exists k,j,e,mid,next.
    - intros [(x & -> & Hrun)|(k & l & e & mid & next & -> & Hfirst & Hclear & Hlast)].
      + exists (Returned x),(u,None),n,0. split; first by rewrite Nat.add_0_r.
        split; first done. rewrite attempt_end. constructor.
      + exists (Raised e),(mid,Some e),k,(S l). split; first done. split; first done.
        rewrite attempt_end. apply cleanup_attempt. by exists next, l.
  Qed.

  Corollary retry_complete w out u :
    (∃ n, run n entry (w,None) out (u,pending out)) <->
    retry_once (λ v r t, ∃ k, attempt k v r t) release w out u.
  Proof.
    split.
    - intros [n Hrun]. apply retry_cost in Hrun as
        [(x & -> & Hrun)|(k & l & e & mid & next & _ & Hfirst & Hclear & Hlast)].
      + left. exists x. split; first done. by exists n.
      + right. exists next. split; last by exists l.
        exists e,mid. split; [by exists k|done].
    - intros [(x & -> & n & Hrun)|(next & (e & mid & [k Hfirst] & Hclear) & [l Hlast])].
      + exists n. apply retry_cost. left. by exists x.
      + exists (k + S l). apply retry_cost. right. by exists k,l,e,mid,next.
  Qed.
End Executions.
