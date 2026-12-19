From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  ExceptionDelivery DeliveryLocal DeliveryMixed.

Section Steps.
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

  (* A boundary step either crosses directly to the next boundary
     or starts delivery after executing a fresh raise. *)
  Inductive boundary : plain -> W * option E -> extended -> W * option E -> Prop :=
  | Immediate q σ r τ :
      stack_step short q σ r τ -> boundary q σ (lift r) τ
  | Started c ks w q e u :
      move python c (w,None) (Continue q (Some e)) u ->
      boundary (Executing (inl c) ks) (w,None) (active q e (begin_delivery d e) ks) (u,None).

  Lemma python_boundary c ks σ op u :
    move python c σ op u ->
    let act := map_command (@inl _ A) (@inl _ B) (prepare_delivery d σ.2 op) in
    boundary (Executing (inl c) ks) σ (transfer act ks) (u,indicator act).
  Proof.
    intros H.
    have Hunchanged : publication d σ.2 op u u ->
        boundary (Executing (inl c) ks) σ
          (lift (transfer (map_command inl inl op) ks)) (u,indicator (map_command (@inl _ A) (@inl _ B) op)).
    { intros Hp. apply Immediate. apply BodyStep. exists op. split; last done. by exists u. }
    destruct σ as [w [old|]], op as [q [e|]|f xs k|r]; try by apply Hunchanged.
    by apply Started.
  Qed.

  Lemma boundary_step p σ r τ :
    stack_step detailed (lift p) σ r τ -> boundary p σ r τ.
  Proof.
    destruct p as [f xs ks|[c|a] ks|out ks|out].
    - inversion 1 as [f0 xs0 ks0 w| | |]; subst.
      have Hstart : begin_body detailed (select detailed f xs w) f xs =
          expand_code (begin_body short (select short f xs w) f xs).
      { cbn [mixed begin_body select]. by destruct (choose f xs w). }
      rewrite Hstart. exact (Immediate _ _ _ _ (EnterBody short f xs ks w)).
    - intros H. apply executing_step in H as
        (act & u & (op & (original & Hmove & ->) & ->) & -> & ->).
      exact (python_boundary _ _ _ _ _ Hmove).
    - intros H. apply executing_step in H as (act & u & (op & Hmove & ->) & -> & ->).
      have H : stack_step short (Executing (inr a) ks) σ
          (transfer (map_command inr inr op) ks)
          (u,indicator (map_command (@inr C _) (@inr K _) op)).
      { apply BodyStep. by exists op. }
      destruct op; exact (Immediate _ _ _ _ H).
    - destruct ks as [|k ks]; inversion 1; subst.
      + exact (Immediate _ _ _ _ (FinishBody short _ out)).
      + destruct k; exact (Immediate _ _ _ _ (ResumeBody short _ ks _ out)).
    - inversion 1.
  Qed.
  Lemma publish_step c ks w q e u :
    move python c (w,None) (Continue q (Some e)) u ->
    stack_step detailed (lift (Executing (inl c) ks)) (w,None)
      (active q e (begin_delivery d e) ks) (u,None).
  Proof.
    intros H. eapply (BodyStep _ _ _ _ (Continue (inl (inr (q,e,begin_delivery d e))) None)).
    exists (Continue (inr (q,e,begin_delivery d e)) None).
    split; last done. by exists (Continue q (Some e)).
  Qed.

  Lemma published_step c ks w q e u t :
    move python c (w,None) (Continue q (Some e)) u ->
    delivery_path d (begin_delivery d e) u t ->
    stack_step short (Executing (inl c) ks) (w,None) (Executing (inl q) ks) (t,Some e).
  Proof.
    intros H Hpath.
    eapply (BodyStep _ _ _ _ (Continue (inl q) (Some e))).
    exists (Continue q (Some e)). split; last done. by exists u.
  Qed.

  Lemma continue_task q e a ks w next u :
    deliver d a w next u ->
    let op := map_command (@inl _ A) (@inl _ B) (finish_delivery (Id:=Id) (K:=K) q e next) in
    stack_step detailed (active q e a ks) (w,None) (transfer op ks) (u,indicator op).
  Proof.
    intros H. apply BodyStep. exists (finish_delivery q e next).
    split; last done. split; first done. by exists next.
  Qed.

  Inductive crossing : plain -> W * option E -> plain -> W * option E -> Prop :=
  | Direct p σ r τ :
      stack_step detailed (lift p) σ (lift r) τ -> crossing p σ r τ
  | Publish c ks w q e u t :
      move python c (w,None) (Continue q (Some e)) u ->
      delivery_path d (begin_delivery d e) u t ->
      crossing (Executing (inl c) ks) (w,None) (Executing (inl q) ks) (t,Some e).

  Lemma cross_python c ks σ op u t :
    move python c σ op u -> publication d σ.2 op u t ->
    let act := map_command (@inl _ A) (@inl _ B) op in
    crossing (Executing (inl c) ks) σ (transfer act ks) (t,indicator act).
  Proof.
    intros H Hp.
    have Hstep := BodyStep detailed (inl (inl c)) ks σ
      (map_command inl inl (prepare_delivery d σ.2 op)) u
      (ltac:(eexists; split; last done; by exists op)).
    destruct σ as [w [old|]], op as [p [e|]|f xs k|r];
      cbn [publication snd] in Hp; subst; try (apply Direct; exact Hstep).
    exact (Publish _ _ _ _ _ _ _ H Hp).
  Qed.

  Lemma expand_short_step p σ r τ : stack_step short p σ r τ -> crossing p σ r τ.
  Proof.
    destruct 1 as [f xs ks w|[c|a] ks σ act t H|k ks w out|w out].
    - apply Direct. cbn [expand_control].
      have Hstart : expand_code (begin_body short (select short f xs w) f xs) =
          begin_body detailed (select detailed f xs w) f xs.
      { cbn [mixed begin_body select]. by destruct (choose f xs w). }
      rewrite Hstart. apply EnterBody.
    - destruct H as (op & (u & Hmove & Hpublished) & ->).
      exact (cross_python _ _ _ _ _ _ Hmove Hpublished).
    - destruct H as (op & Hmove & ->).
      have H := BodyStep detailed (inr a) ks σ (map_command inr inr op) t
        (ltac:(by exists op)).
      destruct op; apply Direct; exact H.
    - apply Direct. destruct k; apply ResumeBody.
    - apply Direct, FinishBody.
  Qed.
End Steps.
