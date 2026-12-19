From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution ExceptionDelivery.

(* A caller's continuation is inert during delivery. On completion
   execution resumes at the original instruction's successor, in the
   final world and with the same exception identity. *)
Section Paths.
  Context {W Id E Frame Native C K A B Task : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame C K.
  Variable native : participant W Id E (option Native) A B.
  Variable d : delivery W E Task.
  Local Notation p := (mixed choose (delivering d python) native).
  Local Notation body c := (body_run p (inl (inl c))).

  Lemma run_delivery c e t w u r after :
    delivery_path d t w u -> body c (u,Some e) r after ->
    body_run p (inl (inr (c,e,t))) (w,None) r after.
  Proof.
    intros H. induction H; intros Hrun.
    - refine (BodyNext p _ _ _ _ _ _ _ _ Hrun).
      exists (Continue (inl c) (Some e)). split; last done. split; first done.
      by exists None.
    - specialize (IHdelivery_path Hrun).
      refine (BodyNext p _ _ _ _ _ _ _ _ IHdelivery_path).
      exists (Continue (inr (c,e,s)) None). split; last done. split; first done.
      by exists (Some s).
  Qed.

  Lemma run_delivered_next a σ c w err u r after :
    move python a σ (Continue c err) w ->
    (match σ.2, err with
     | None, Some e => delivery_path d (begin_delivery d e) w u
     | _, _ => u = w
     end) ->
    body c (u,err) r after -> body a σ r after.
  Proof.
    intros Hstep Hdelivery Hrun.
    have Hmove : progress_body p (inl (inl a)) σ
        (map_command inl inl (prepare_delivery d σ.2 (Continue c err : command Id E C K))) w.
    { eexists. split; last done. by exists (Continue c err). }
    destruct σ as [v [e|]], err as [z|]; cbn in Hdelivery; subst.
    - exact (BodyNext p _ _ _ _ _ _ _ Hmove Hrun).
    - exact (BodyNext p _ _ _ _ _ _ _ Hmove Hrun).
    - exact (BodyNext p _ _ _ _ _ _ _ Hmove (run_delivery c z _ _ _ _ _ Hdelivery Hrun)).
    - exact (BodyNext p _ _ _ _ _ _ _ Hmove Hrun).
  Qed.

  Lemma run_delivered_call a σ f xs k w r u out after :
    move python a σ (Request f xs k) w ->
    call (stack_semantics p) f xs w r u ->
    body (restore python k r) (u,pending r) out after ->
    body a σ out after.
  Proof.
    intros H Hcall Hrun. refine (BodyCall p _ _ f xs (inl k) w r u _ _ _ Hcall Hrun).
    exists (Request f xs k). split; last done. by exists (Request f xs k).
  Qed.

  Lemma run_delivered_reply c σ r after :
    move python c σ (Respond r) after -> body c σ r after.
  Proof.
    intros H. apply BodyReply. exists (Respond r). split; last done. by exists (Respond r).
  Qed.
End Paths.
