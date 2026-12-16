From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import Lockstep SequentialRuns StackWP StackRuns RetryStackRuns
  HandlerControl.

Definition scope_program {W Id Frame Native C K}
    (p : handler_stack Id -> procedures W Id Id Frame Native C K) s :=
  stack_sequence (p s).
Definition callback_start {Id C K} (handle e : Id) : control Id Id C K :=
  Dispatching handle [e] [].

Section Runs.
  Context {W Id Frame Native C K : Type}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable handle : Id.
  Local Notation inner := (scope_program p).
  Local Notation m := (handler_sequence inner s (callback_start handle)).
  Local Notation exit := (completes_in m).
  Local Notation start f xs := (Dispatching f xs []).
  Local Notation body f xs := (run_scope inner s None (start f xs)).
  Local Notation under e := (push_frame (Some e) s).
  Local Notation calls := (λ scope, stack_semantics (p scope)).

  Lemma leave_handler n w e r restored out τ :
    exit n (LeaveHandler e r) (w,pending r) (restored,out) τ <->
      n = 1 ∧ restored = s ∧ out = r ∧ τ = (w,pending r).
  Proof.
    split.
    - destruct n as [|n]; first by inversion 1.
      intros (q & υ & Hstep & Hrest)%completes_more.
      change (handler_advance inner s (callback_start handle)
        (LeaveHandler e r) (w,pending r) q υ) in Hstep.
      inversion Hstep; subst.
      apply (completes_value m n (s,r)) in Hrest as [-> [[= <- <-] <-]]. done.
    - intros [-> [-> [-> ->]]]. apply completes_more.
      exists (ScopeResult s r),(w,pending r). split; [apply LeaveStep|constructor].
  Qed.

  Lemma catch_handler n w e restored out u err :
    exit n (CatchException e) (w,Some e) (restored,out) (u,err) <->
    restored = s ∧ err = pending out ∧
      ∃ l, n = S (l + 1) ∧ completes_in (inner (under e)) l (start handle [e])
        (w,None) out (u,pending out).
  Proof.
    split.
    - destruct n as [|n]; first by inversion 1.
      intros (q & υ & Hstep & Hrest)%completes_more.
      change (handler_advance inner s (callback_start handle)
        (CatchException e) (w,Some e) q υ) in Hstep.
      inversion Hstep; subst.
      apply (completes_bind _ _ _ (scope_context _ _ _ (Some e))) in Hrest
        as (r & [mid indicator] & l & k & -> & Hrun & Hlast).
      have Hind := stack_attempt_indicator _ _ _ _ _ _ _ _ Hrun. subst indicator.
      rewrite scope_end in Hlast. apply leave_handler in Hlast as [-> [-> [-> [= -> ->]]]].
      split; first done. split; first done. by exists l.
    - intros [-> [-> (l & -> & Hrun)]]. apply completes_more.
      exists (run_scope inner s (Some e) (callback_start handle e)),(w,None).
      split; first apply CatchStep.
      apply (completes_bind _ _ _ (scope_context _ _ _ (Some e))).
      exists out,(u,pending out),l,1. split; first done. split; first done.
      rewrite scope_end. by apply leave_handler.
  Qed.

  (* The two administrative steps transfer and restore the handled
     exception. Failure in the second call is not caught a second time. *)
  Theorem handler_cost f xs n w restored out u err :
    exit n (body f xs) (w,None) (restored,out) (u,err) <->
      restored = s ∧ err = pending out ∧
      ((∃ x, out = Returned x ∧ completes_in (inner s) n (start f xs)
          (w,None) out (u,pending out)) ∨
       ∃ k e mid l, n = k + S (l + 1) ∧
         completes_in (inner s) k (start f xs) (w,None) (Raised e) (mid,Some e) ∧
         completes_in (inner (under e)) l (start handle [e]) (mid,None) out (u,pending out)).
  Proof.
    rewrite (completes_bind _ _ _ (scope_context _ _ _ None)). split.
    - intros ([x|e] & [mid ind] & k & l & -> & Hrun & Hlast);
        have Hind := stack_attempt_indicator _ _ _ _ _ _ _ _ Hrun;
        subst ind; rewrite scope_end in Hlast.
      + apply (completes_value m l (s,Returned x)) in Hlast as [-> [[= <- <-] [= <- <-]]].
        rewrite Nat.add_0_r. split; first done. split; first done. left. by exists x.
      + apply catch_handler in Hlast as [-> [-> (j & -> & Hhandler)]].
        split; first done. split; first done. right. by exists k,e,mid,j.
    - intros [-> [-> [(x & -> & Hrun)|(k & e & mid & l & -> & Hfirst & Hlast)]]].
      + exists (Returned x),(u,None),n,0. split; first by rewrite Nat.add_0_r.
        split; first done. rewrite scope_end. constructor.
      + exists (Raised e),(mid,Some e),k,(S (l + 1)). split; first done. split; first done.
        rewrite scope_end. apply catch_handler. split; first done. split; first done. by exists l.
  Qed.

  Theorem handler_execution f xs w restored out u err :
    (∃ n, exit n (body f xs) (w,None) (restored,out) (u,err)) <->
      restored = s ∧ err = pending out ∧ handled_call calls s f xs handle w out u.
  Proof.
    split.
    - intros [n Hrun]. apply handler_cost in Hrun as [-> [-> Hcases]].
      split; first done. split; first done.
      destruct Hcases as [(x & -> & Hrun)|(k & e & mid & l & _ & Hfirst & Hlast)].
      + left. exists x. split; first done. apply call_termination. by exists n.
      + right. exists e,mid. split; apply call_termination; [by exists k|by exists l].
    - intros [-> [-> [(x & -> & Hrun)|(e & mid & Hfirst & Hlast)]]].
      + apply call_termination in Hrun as [n Hrun]. exists n. apply handler_cost.
        split; first done. split; first done. left. by exists x.
      + apply call_termination in Hfirst as [k Hfirst]. apply call_termination in Hlast as [l Hlast].
        exists (k + S (l + 1)). apply handler_cost.
        split; first done. split; first done. right. by exists k,e,mid,l.
  Qed.
End Runs.
