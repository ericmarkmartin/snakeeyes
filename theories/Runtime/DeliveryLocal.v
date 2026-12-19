From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants OpenExecution
  ExceptionDelivery.

Section Committed.
  Context {W Id E Label C K Task : Type}.
  Variable d : delivery W E Task.
  Variable producer : participant W Id E Label C K.
  Local Notation signal := (command Id E C K).
  Local Notation wrapped := (delivering d producer).

  (* A specification for completed local runs. A new pending exception
     includes the whole binding path following the producer's step.
     All other commands keep the world that the step produced. *)
  Definition publication (err : option E) (op : signal) (u t : W) :=
    match op with
    | Continue _ (Some e) =>
        match err with None => delivery_path d (begin_delivery d e) u t | _ => t = u end
    | _ => t = u
    end.

  Definition committed_move c σ (op : signal) t :=
    ∃ u, move producer c σ op u ∧ publication σ.2 op u t.

  Definition committed : participant W Id E Label C K :=
    Participant (launch producer) committed_move (restore producer).

  Variable calls : positional W Id E.
  Local Notation run := (local_run wrapped calls).
  Local Notation spec := (local_run committed calls).

  Lemma expand_publication c e task w u r t :
    delivery_path d task w u -> run (inl c) (u,Some e) r t ->
    run (inr (c,e,task)) (w,None) r t.
  Proof.
    intros H. induction H; intros Hrun.
    - refine (LocalNext wrapped calls _ _ _ _ _ _ _ _ Hrun).
      split; first done. by exists None.
    - specialize (IHdelivery_path Hrun).
      refine (LocalNext wrapped calls _ _ _ _ _ _ _ _ IHdelivery_path).
      split; first done. by exists (Some s).
  Qed.

  Lemma expand_committed c σ r t : spec c σ r t -> run (inl c) σ r t.
  Proof.
    induction 1 as [c σ r t (u & H & ->)|c [w err] q v pending r t (u & H & Hp) _ IH|
      c σ f xs k v r mid out t (u & H & ->) Hcall _ IH].
    - apply LocalReply. by exists (Respond r).
    - have Hmove : move wrapped (inl c) (w,err)
        (prepare_delivery d err (Continue q pending : signal)) u.
      { by exists (Continue q pending). }
      destruct err as [e|], pending as [z|]; cbn [publication snd] in Hp; subst.
      + exact (LocalNext _ _ _ _ _ _ _ _ _ Hmove IH).
      + exact (LocalNext _ _ _ _ _ _ _ _ _ Hmove IH).
      + exact (LocalNext _ _ _ _ _ _ _ _ _ Hmove (expand_publication q z _ _ _ _ _ Hp IH)).
      + exact (LocalNext _ _ _ _ _ _ _ _ _ Hmove IH).
    - eapply LocalRequest; [|exact Hcall|exact IH]. by exists (Request f xs k).
  Qed.

  (* A subrun inside delivery must complete that path before the
     producer can resume. This also rules out requests or early replies
     from a partially executed delivery task. *)
  Definition collapse code (σ : W * option E) r t :=
    match code with
    | inl c => spec c σ r t
    | inr (c,e,q) => σ.2 = None ∧
        ∃ u, delivery_path d q σ.1 u ∧ spec c (u,Some e) r t
    end.

  Lemma collapse_delivering code σ r t : run code σ r t -> collapse code σ r t.
  Proof.
    induction 1 as [a [w err] r t H|a [w err] q u b r t H _ IH|
      a [w err] f xs k u v mid r t H Hcall _ IH]; destruct a as [c|[[c e] task]].
    - destruct H as ([p b|g ys k|out] & H & Heq); try discriminate.
      { destruct err,b; discriminate. }
      injection Heq as <-. apply LocalReply. by exists t.
    - destruct H as [_ ([q|] & _ & Heq)]; discriminate.
    - destruct H as ([p z|g ys k|out] & H & Heq); try discriminate.
      destruct err as [old|], z as [raised|]; injection Heq as Hq Hb; subst q b.
      + eapply LocalNext; last exact IH. by exists u.
      + eapply LocalNext; last exact IH. by exists u.
      + destruct IH as [_ (v & Hpath & Hrun)].
        eapply LocalNext; last exact Hrun. by exists u.
      + eapply LocalNext; last exact IH. by exists u.
    - destruct H as [Hclear ([next|] & Hstep & Heq)]; injection Heq as Hq Hb; subst q b;
        (split; first exact Hclear).
      + destruct IH as [_ (v & Hpath & Hrun)]. exists v. split; last done.
        exact (DeliveryMore d _ _ _ _ _ Hstep Hpath).
      + exists u. split; last exact IH. by apply DeliveryDone.
    - destruct H as ([p b|g ys j|out] & H & Heq); try discriminate.
      { destruct err,b; discriminate. }
      injection Heq as Hf Hxs Hk. subst f xs k. eapply LocalRequest; [|exact Hcall|exact IH]. by exists u.
    - destruct H as [_ ([q|] & _ & Heq)]; discriminate.
  Qed.

  Theorem delivery_local c σ r t : run (inl c) σ r t <-> spec c σ r t.
  Proof. split; [apply (collapse_delivering (inl c))|apply expand_committed]. Qed.
End Committed.
