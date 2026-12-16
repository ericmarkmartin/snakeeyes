From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution.

(* A suspended caller can make assumptions about its result only
   when these are justified by the called computation. A stack of
   such obligations is a proof invariant, not part of the machine. *)
Section Stack.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Variable active : C -> W * option E -> Prop.
  Local Notation result := (api_result Id E).
  Local Notation nested := (call (stack_semantics p)).
  Local Notation start f xs w := (begin_body p (select p f xs w) f xs).

  Fixpoint future_stack (ks : list K) (possible : result -> W -> Prop) : Prop :=
    match ks with
    | [] => True
    | k :: rest =>
        ∀ r w, possible r w ->
          let c := resume_body p k r in
          active c (w,pending r) ∧ future_stack rest (body_run p c (w,pending r))
    end.

  Definition future_control q (σ : W * option E) :=
    match q with
    | Dispatching f xs ks => future_stack ks (nested f xs σ.1)
    | Executing c ks => active c σ ∧ future_stack ks (body_run p c σ)
    | Returning out ks => future_stack ks (λ r w, r = out ∧ w = σ.1)
    | Finished _ => True
    end.

  (* No existence of a call result is required. A divergent call
     never enters the resumption. A failing call passes its actual
     pending exception to the caller. *)
  Definition future_command cmd w :=
    match cmd with
    | Continue c err => active c (w,err)
    | Request f xs k => ∀ r after, nested f xs w r after ->
        active (resume_body p k r) (after,pending r)
    | Respond _ => True
    end.

  Lemma future_subset ks (old new : result -> W -> Prop) :
    future_stack ks old ->
    (∀ r w, new r w -> old r w) ->
    future_stack ks new.
  Proof. destruct ks; first done. intros H Hin r w Hr. by apply H, Hin. Qed.

  Record future_rules := FutureRules {
    future_entry : ∀ f xs w, active (start f xs w) (w,None);
    future_body : ∀ c σ cmd w, active c σ ->
      progress_body p c σ cmd w -> future_command cmd w
  }.

  Theorem future_preserved q σ r τ :
    future_rules -> future_control q σ -> stack_step p q σ r τ -> future_control r τ.
  Proof.
    intros [Hentry Hbody] Hq Hstep.
    destruct Hstep as [f xs ks w|c ks σ cmd w Hrun|k ks w out|w out].
    - split; [apply Hentry|done].
    - destruct Hq as [Hactive Hks]. specialize (Hbody _ _ _ _ Hactive Hrun).
      destruct cmd as [next err|f xs k|result].
      + split; first done. eapply future_subset; first exact Hks.
        intros r u Hr. by eapply BodyNext.
      + intros r u Hr. split; first by apply Hbody.
        eapply future_subset; first exact Hks. intros out after Hresume.
        exact (BodyCall _ _ _ _ _ _ _ _ _ _ _ Hrun Hr Hresume).
      + eapply future_subset; first exact Hks. intros r u [-> ->].
        by apply BodyReply.
    - by apply (Hq out w).
    - done.
  Qed.
End Stack.
