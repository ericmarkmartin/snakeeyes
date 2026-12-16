From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import Lockstep FrameExecution StackWP.

Section Prefix.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation lang := (stack_language p).
  Local Notation side := (stack_sequence p).
  Local Notation state := (W * option E)%type.

  (* Stop anywhere in the live stack, without requiring a final
     answer or a particular private machine representation. *)
  Definition stack_prefix (q : control Id E C K) (σ : state)
      (last : control Id E C K) (τ : state) :=
    ∃ n, nsteps (Λ:=lang) n ([q],σ) [] ([last],τ).

  Lemma prefix_done q σ : stack_prefix q σ q σ.
  Proof. exists 0. constructor. Qed.

  Lemma prefix_step q σ next τ last υ :
    stack_step p q σ next τ ->
    stack_prefix next τ last υ -> stack_prefix q σ last υ.
  Proof.
    intros Hstep [n Hrun]. exists (S n). apply (sequential_more side). by exists next,τ.
  Qed.

  Lemma prefix_one q σ next τ :
    stack_step p q σ next τ -> stack_prefix q σ next τ.
  Proof. intros H. eapply prefix_step; [exact H|apply prefix_done]. Qed.

  Theorem prefix_then q σ next τ last υ :
    stack_prefix q σ next τ ->
    stack_prefix next τ last υ -> stack_prefix q σ last υ.
  Proof.
    intros [n Hsteps] Hmore. induction n as [|n IH] in q,σ,Hsteps |- *.
    - by inversion Hsteps; subst.
    - apply (sequential_more side) in Hsteps as (r & v & Hstep & Hrun).
      eapply prefix_step; [exact Hstep|by apply IH].
  Qed.

  Lemma prefix_run c σ r w ks last υ :
    body_run p c σ r w ->
    stack_prefix (Returning r ks) (w,pending r) last υ ->
    stack_prefix (Executing c ks) σ last υ.
  Proof.
    intros Hbody. revert ks.
    induction Hbody as [c σ v u Hreply|c σ next u err v a Hmove _ IH|
      c σ f xs k u v mid r stop Hcall _ IHcall _ IHresume]; intros ks Hrest.
    - eapply prefix_step; first exact (BodyStep p c ks _ _ _ Hreply). done.
    - eapply prefix_step; first exact (BodyStep p c ks _ _ _ Hmove). by apply IH.
    - eapply prefix_step; first exact (BodyStep p c ks _ _ _ Hcall).
      eapply prefix_step; first apply EnterBody. apply IHcall.
      eapply prefix_step; first apply ResumeBody. by apply IHresume.
  Qed.

  (* The active call may make arbitrarily many nested requests. Every
     suspended caller is unchanged when control reaches its return. *)
  Theorem prefix_returns f xs w out after ks :
    call (stack_semantics p) f xs w out after ->
    stack_prefix (Dispatching f xs ks) (w,None) (Returning out ks) (after,pending out).
  Proof.
    intros Hcall. eapply prefix_step; first apply EnterBody.
    eapply prefix_run; [exact Hcall|apply prefix_done].
  Qed.

  Theorem prefix_resume f xs w out after k ks :
    call (stack_semantics p) f xs w out after ->
    stack_prefix (Dispatching f xs (k::ks)) (w,None)
      (Executing (resume_body p k out) ks) (after,pending out).
  Proof.
    intros Hcall. eapply prefix_then; first exact (prefix_returns _ _ _ _ _ _ Hcall).
    apply prefix_one, ResumeBody.
  Qed.
End Prefix.
