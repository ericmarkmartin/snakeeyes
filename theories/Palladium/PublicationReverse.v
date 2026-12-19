From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  ExceptionDelivery DeliveryLocal DeliveryProgress DeliveryMixed DeliverySteps.
From SnakeEyes.Palladium Require Import Lockstep StackWP StackRuns SequentialInvariant PublicationSafety.

Section Reverse.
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

  Variable post : api_result Id E -> W * option E -> Prop.
  Variable J : extended -> W * option E -> Prop.
  Hypothesis HJ : safe_invariant (stack_sequence detailed) post J.

  (* Hiding all delivery steps can erase the only available move
     if the task always diverges. One completing path suffices for
     progress of the shorter program, with no determinism required. *)
  Definition can_publish :=
    ∀ c ks w q e u, J (lift (Executing (inl c) ks)) (w,None) ->
      move python c (w,None) (Continue q (Some e)) u ->
      ∃ t, delivery_path d (begin_delivery d e) u t.

  Lemma publication_suffix q e ks a w t :
    delivery_path d a w t -> J (active q e a ks) (w,None) ->
    J (lift (Executing (inl q) ks)) (t,Some e).
  Proof.
    induction 1 as [a w t H|a w b u t H _ IH]; intros Ha.
    - exact (invariant_step HJ _ _ _ _ Ha (continue_task choose d python native q e a ks w None t H)).
    - apply IH. exact (invariant_step HJ _ _ _ _ Ha
        (continue_task choose d python native q e a ks w (Some b) u H)).
  Qed.

  Lemma compact_step p σ r τ :
    J (lift p) σ -> stack_step short p σ r τ -> J (lift r) τ.
  Proof.
    intros H Hstep.
    destruct (expand_short_step choose d python native p σ r τ Hstep)
      as [p σ r τ Hmove|c ks w q e u t Hmove Hpath].
    - exact (invariant_step HJ _ _ _ _ H Hmove).
    - apply (publication_suffix q e ks _ _ t Hpath).
      exact (invariant_step HJ _ _ _ _ H (publish_step choose d python native c ks w q e u Hmove)).
  Qed.

  Theorem compact_invariant :
    can_publish -> safe_invariant (stack_sequence short) post (λ p σ, J (lift p) σ).
  Proof.
    intros Hfinish. constructor.
    - exact (invariant_result HJ).
    - intros p σ H Hactive.
      have Hd : completed (lift p) = None by destruct p.
      destruct (invariant_progress HJ _ _ H Hd) as (r & τ & Hstep).
      destruct (boundary_step choose d python native p σ r τ Hstep)
        as [p σ r τ Hmove|c ks w q e u Hmove].
      + by exists r,τ.
      + destruct (Hfinish _ _ _ _ _ _ H Hmove) as (t & Hpath).
        do 2 eexists. exact (published_step choose d python native _ _ _ _ _ _ _ Hmove Hpath).
    - exact compact_step.
  Qed.

  Theorem compact_adequate q σ :
    can_publish -> J (lift q) σ ->
    adequate (Λ:=stack_language short) NotStuck q σ post.
  Proof.
    intros Hfinish Hinit.
    exact (invariant_adequacy _ _ _ (compact_invariant Hfinish) _ _ Hinit).
  Qed.
End Reverse.
