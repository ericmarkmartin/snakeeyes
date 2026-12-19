From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  ExceptionDelivery DeliveryLocal DeliveryProgress DeliveryMixed DeliverySteps.
From SnakeEyes.Palladium Require Import Lockstep StackWP StackRuns SequentialInvariant.

Section Publication.
  Context {W Id E Frame Native C K A B Task : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable d : delivery W E Task.
  Variable python : participant W Id E Frame C K.
  Variable native : participant W Id E (option Native) A B.
  Local Notation detailed := (mixed choose (delivering d python) native).
  Local Notation short := (mixed choose (committed d python) native).
  Local Notation plain := (control Id E (C + A) (K + B)).
  Local Notation extended := (control Id E ((C + C * E * Task) + A) (K + B)).
  Local Notation lift := (@expand_control Id E C K A B Task).
  Local Notation active c e task ks := (Executing (inl (inr (c,e,task))) ks).

  (* This equivalence includes arbitrary suspended continuations.
     It makes no claim about incomplete executions. *)
  Theorem publication_runs q σ r t :
    stack_terminates detailed (lift q) σ r t <-> stack_terminates short q σ r t.
  Proof. by rewrite !stack_termination delivery_stack_result. Qed.

  Variable post : api_result Id E -> W * option E -> Prop.
  Variable I : plain -> W * option E -> Prop.
  Hypothesis HI : safe_invariant (stack_sequence short) post I.

  (* The binding has to make progress on every fresh raise allowed
     by the invariant, even if some other choice of the producer
     returns immediately. Delivery itself may diverge. *)
  Definition publishes_safely :=
    ∀ c ks w q e u, I (Executing (inl c) ks) (w,None) ->
      move python c (w,None) (Continue q (Some e)) u ->
      delivery_safe d (begin_delivery d e) u (λ _, True).

  Inductive in_publication : extended -> W * option E -> Prop :=
  | Between q σ : I q σ -> in_publication (lift q) σ
  | Publishing q e a ks w :
      delivery_safe d a w (λ t, I (Executing (inl q) ks) (t,Some e)) ->
      in_publication (active q e a ks) (w,None).

  Lemma boundary_progress q σ :
    I q σ -> completed (lift q) = None ->
    ∃ r τ, stack_step detailed (lift q) σ r τ.
  Proof.
    intros H Hactive. have Hplain : completed q = None by destruct q.
    destruct (invariant_progress HI q σ H Hplain) as (r & τ & Hstep).
    destruct (expand_short_step choose d python native q σ r τ Hstep)
      as [p σ r τ Hmove|c ks w p e u t Hmove Hpath].
    - by exists (lift r),τ.
    - do 2 eexists. exact (publish_step choose d python native _ _ _ _ _ _ Hmove).
  Qed.

  Lemma remain_safe :
    publishes_safely ->
    ∀ p σ r τ, in_publication p σ -> stack_step detailed p σ r τ ->
      in_publication r τ.
  Proof.
    intros Hready p σ r τ H Hmove. destruct H as [q σ H|q e a ks w H].
    - destruct (boundary_step choose d python native _ _ _ _ Hmove)
        as [p σ r τ Hstep|c ks w p e u Hraise].
      + apply Between. exact (invariant_step HI _ _ _ _ H Hstep).
      + apply Publishing.
        apply (delivery_strengthen d _ _ _ _ (Hready _ _ _ _ _ _ H Hraise)).
        intros t Hpath _. apply (invariant_step HI _ _ _ _ H).
        exact (published_step choose d python native _ _ _ _ _ _ _ Hraise Hpath).
    - apply executing_step in Hmove as
        (op & u & (cmd & [_ (next & Hstep & ->)] & ->) & -> & ->).
      have Hnext := proj2 (delivery_progress d _ _ _ H) next u Hstep.
      destruct next as [b|].
      + by apply Publishing.
      + exact (Between (Executing (inl q) ks) (u,Some e) Hnext).
  Qed.

  Theorem publication_invariant :
    publishes_safely -> safe_invariant (stack_sequence detailed) post in_publication.
  Proof.
    intros Hready. constructor.
    - intros v σ H. change (in_publication (CallStack.Finished v) σ) in H.
      inversion H as [q τ Hq Heq|]; subst.
      destruct q; try discriminate. injection Heq as ->. exact (invariant_result HI _ _ Hq).
    - intros p σ H Hactive. destruct H as [q σ H|q e a ks w H].
      + by apply boundary_progress.
      + destruct (proj1 (delivery_progress d _ _ _ H)) as (next & u & Hstep).
        do 2 eexists. exact (continue_task choose d python native q e a ks w next u Hstep).
    - exact (remain_safe Hready).
  Qed.

  Theorem publication_adequate q σ :
    publishes_safely -> I q σ ->
    adequate (Λ:=stack_language detailed) NotStuck (lift q) σ post.
  Proof.
    intros Hready Hstart.
    exact (invariant_adequacy _ _ _ (publication_invariant Hready) _ _ (Between _ _ Hstart)).
  Qed.
End Publication.
